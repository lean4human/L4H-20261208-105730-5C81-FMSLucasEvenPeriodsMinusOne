import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Bounds.Basic

/-- The Lucas recurrence for q = -1, computed modulo m from a pair of initial values. -/
def fmsLucasRecurrence {m : ℕ} (p a b : ZMod m) : ℕ → ZMod m
  | 0 => a
  | 1 => b
  | n + 2 => p * fmsLucasRecurrence p a b (n + 1) + fmsLucasRecurrence p a b n

/-- Definition 2.7: the least positive return of the initial pair. -/
def fmsIsLeastPeriod {m : ℕ} (s : ℕ → ZMod m) (r : ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ s k = s 0 ∧ s (k + 1) = s 1} r

/-- Question 5.3 of Fiebig, Mbirika and Spilker (arXiv:2408.14632v2). -/
def wishpool_target_prop : Prop :=
  ∀ (p : ℤ) (m : ℕ), p ≠ 0 → Even p → Even m → 2 < m →
    let U := fmsLucasRecurrence (p : ZMod m) 0 1
    let V := fmsLucasRecurrence (p : ZMod m) 2 (p : ZMod m)
    (∃ r : ℕ, 0 < r ∧ V r = 0) →
    ∃ t : ℕ, fmsIsLeastPeriod U t ∧ fmsIsLeastPeriod V t
