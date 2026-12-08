-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.LucasEvenPeriods

open D5.S1.Recurrence.LucasEvenDescent D5.S1.Recurrence.LucasCompanion
open Matrix

private theorem fmsRecurrence_agrees {m : ℕ} (p a b : ZMod m) (f : ℤ → ZMod m)
    (h0 : f 0 = a) (h1 : f 1 = b)
    (hrec : ∀ n : ℤ, f (n + 2) = p * f (n + 1) + f n) (n : ℕ) :
    fmsLucasRecurrence p a b n = f (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [fmsLucasRecurrence] using h0.symm
  | one => simpa [fmsLucasRecurrence] using h1.symm
  | more n hn hn1 =>
    simpa only [fmsLucasRecurrence, hn, hn1, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      (hrec (n : ℤ)).symm

private theorem fmsMatrixPeriod_iff {m : ℕ} (p : ZMod m) (q : (ZMod m)ˣ) (k : ℕ) :
    matrixPeriod p q ∣ k ↔ lucasU p q (k : ℤ) = 0 ∧ lucasU p q ((k : ℤ) + 1) = 1 := by
  have hshape : (↑(companion p q ^ (k : ℤ)) : Matrix (Fin 2) (Fin 2) (ZMod m)) =
      !![lucasU p q ((k : ℤ) + 1), -(q : ZMod m) * lucasU p q (k : ℤ);
         lucasU p q (k : ℤ), lucasU p q ((k : ℤ) + 1) - p * lucasU p q (k : ℤ)] :=
    companion_power_shape p q k
  have hpower : matrixPeriod p q ∣ k ↔ companion p q ^ (k : ℤ) = 1 := by
    simpa only [Int.natCast_dvd_natCast] using (companion_zpow_eq_one_iff p q (k : ℤ)).symm
  rw [hpower]
  constructor
  · intro h
    rw [h, Units.val_one] at hshape
    exact ⟨by simpa using (congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M 1 0) hshape).symm,
      by simpa using (congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M 0 0) hshape).symm⟩
  · rintro ⟨h0, h1⟩
    apply Units.ext
    rw [hshape, h0, h1, Units.val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem fmsPeriodic_iff {m : ℕ} (p : ZMod m) (f : ℤ → ZMod m)
    (hrec : ∀ n : ℤ, f (n + 2) = p * f (n + 1) + f n) (k : ℤ) :
    Function.Periodic f k ↔ f k = f 0 ∧ f (k + 1) = f 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa [add_comm] using h 1⟩
  · rintro ⟨h0, h1⟩ n
    have hshift (i : ℤ) : f (i + 2 + k) = p * f (i + 1 + k) + f (i + k) := by
      simpa only [add_right_comm i] using hrec (i + k)
    have pair (i : ℤ) : f (i + k) = f i ∧ f (i + 1 + k) = f (i + 1) := by
      refine i.inductionOn' 0 ?_ ?_ ?_
      · exact ⟨by simpa using h0, by simpa only [zero_add, add_comm 1 k] using h1⟩
      · intro j _ hj
        refine ⟨hj.2, ?_⟩
        rw [show j + 1 + 1 = j + 2 by omega, hshift, hrec, hj.1, hj.2]
      · intro j _ hj
        have hleft := hshift (j - 1)
        have hright := hrec (j - 1)
        rw [show j - 1 + 2 = j + 1 by omega] at hleft hright
        rw [sub_add_cancel] at hleft hright ⊢
        rw [hj.1, hj.2] at hleft
        exact ⟨add_left_cancel (hleft.symm.trans hright), hj.1⟩
    exact (pair n).1

theorem wishpool_solution : wishpool_target_prop := by
  intro p m _ hp hmEven hm
  let P : ZMod m := p
  let Q : (ZMod m)ˣ := Units.map (Int.castRingHom (ZMod m)).toMonoidHom (-1 : ℤˣ)
  let U := fmsLucasRecurrence P 0 1
  let V := fmsLucasRecurrence P 2 P
  change (∃ r : ℕ, 0 < r ∧ V r = 0) → ∃ t : ℕ, fmsIsLeastPeriod U t ∧ fmsIsLeastPeriod V t
  rintro ⟨r, hr, hz⟩
  have hQ : (Q : ZMod m) = -1 := by simp [Q]
  obtain ⟨hU0, hU1, hUrec⟩ := lucas_recurrence P Q
  obtain ⟨hV0, hV1, hVrec⟩ := lucasV_recurrence P Q
  simp only [hQ, neg_one_mul, sub_neg_eq_add] at hUrec hVrec
  have hU (n : ℕ) : U n = lucasU P Q (n : ℤ) :=
    fmsRecurrence_agrees P 0 1 (lucasU P Q) hU0 hU1 hUrec n
  have hV (n : ℕ) : V n = lucasV P Q (n : ℤ) :=
    fmsRecurrence_agrees P 2 P (lucasV P Q) hV0 hV1 hVrec n
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have heq : matrixPeriod P Q = companionPeriod P Q :=
    (D5.S1.Recurrence.LucasEvenPeriods.even_lucas_periods p (-1) m hp hmEven hm
      ⟨r, hr, (hV r).symm.trans hz⟩).2 (fun h => hne h.1)
  have hUperiod (k : ℕ) :
      matrixPeriod P Q ∣ k ↔ U k = U 0 ∧ U (k + 1) = U 1 := by
    simpa only [hU, Nat.cast_zero, Nat.cast_one, Nat.cast_add, hU0, hU1] using
      fmsMatrixPeriod_iff P Q k
  have hVperiod (k : ℕ) :
      companionPeriod P Q ∣ k ↔ V k = V 0 ∧ V (k + 1) = V 1 := by
    simpa only [hV, Nat.cast_zero, Nat.cast_one, Nat.cast_add] using
      (companionPeriod_dvd_iff P Q k).trans (fmsPeriodic_iff P (lucasV P Q) hVrec (k : ℤ))
  have hpos : 0 < matrixPeriod P Q := matrixPeriod_zmod_pos m (by omega) P Q
  refine ⟨matrixPeriod P Q, ⟨⟨hpos, (hUperiod _).1 (dvd_refl _)⟩, ?_⟩,
    ⟨⟨hpos, (hVperiod _).1 (heq ▸ dvd_refl _)⟩, ?_⟩⟩
  · intro k hk
    exact Nat.le_of_dvd hk.1 ((hUperiod k).2 hk.2)
  · intro k hk
    rw [heq]
    exact Nat.le_of_dvd hk.1 ((hVperiod k).2 hk.2)
