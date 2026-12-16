-- Prove2me | solution 1 for Sublemma.MO.mo_496439
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:30:45.203622+00:00
-- url     : https://prove2.me/submissions/bd57698c-8e57-470b-b775-b03ff7b90ad4

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Int

set_option autoImplicit false
open NumberField

theorem solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 4 →
    ∀ p : ℕ, p.Prime → ∀ q : Ideal (𝓞 K), q.IsPrime → q.LiesOver (Ideal.span {(p : ℤ)}) →
      1 < q.ramificationIdx ℤ → p ∣ q.ramificationIdx ℤ → p = 2 ∨ p = 3 := by
  intro K _ _ hK p hp q hq hqp he hd
  let : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let P := Ideal.span {(p : ℤ)}
  let : Fintype (P.primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) P).fintype
  let Q : P.primesOver (𝓞 K) := ⟨q, hq, hqp⟩
  have hb : q.ramificationIdx ℤ ≤ 4 := by
    calc
      _ ≤ q.ramificationIdx ℤ * q.inertiaDeg ℤ :=
        Nat.le_mul_of_pos_right _ (q.inertiaDeg_pos ℤ)
      _ ≤ ∑ r : P.primesOver (𝓞 K), r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ :=
        Finset.single_le_sum (f := fun r : P.primesOver (𝓞 K) =>
          r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
      _ = 4 := by rw [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank, hK]
  have hle := Nat.le_of_dvd (by omega : 0 < q.ramificationIdx ℤ) hd
  have := hp.two_le
  rcases hp.eq_two_or_odd with h | h <;> omega
