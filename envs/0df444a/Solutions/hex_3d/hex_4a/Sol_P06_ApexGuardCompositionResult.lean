-- Prove2me | solution 1 for P06_ApexGuardCompositionResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T12:04:13.232644+00:00
-- url     : https://prove2.me/submissions/bbe7cd17-5a49-40b9-98d2-28e982a90b88

import Definitions.hex_07.hex_55.Def_P06_ApexGuardCompositionModel
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

noncomputable section
namespace P06ApexGuardComposition

local instance : CharP P 2 :=
  charP_of_injective_algebraMap
    (R := ZMod 2) (A := P)
    (MvPolynomial.C_injective Nat (ZMod 2)) 2

private theorem guard_identity (q : Nat) (w : Nat → P) :
    apexCoverage q w + guardSum q w = 1 := by
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  induction q with
  | zero =>
      simp [apexCoverage, guardSum]
  | succ q ih =>
      have hguard : guardSum (q + 1) w = guardSum q w + apexGuard w q := by
        unfold guardSum
        rw [Finset.sum_range_succ]
      rw [apexCoverage, Finset.prod_range_succ, hguard]
      calc
        apexCoverage q w * (1 + w q) + (guardSum q w + apexGuard w q) =
            (apexCoverage q w + guardSum q w) +
              apexCoverage q w * w q + w q * apexCoverage q w := by
                simp [apexGuard, guardPrefix, apexCoverage]
                ring
        _ = 1 + apexCoverage q w * w q + w q * apexCoverage q w := by rw [ih]
        _ = 1 := by
          ring_nf
          rw [htwo]
          simp

private theorem guarded_reuse {q : Nat} {ι : Type} [Fintype ι]
    (w : Nat → P) (Q oldSlot nativeLift zeroLift : Nat → ι → P)
    (oldCertificate : ∀ a ∈ Finset.range q,
      (∑ i : ι, Q a i * oldSlot a i) = 1)
    (liftNative : ∀ a ∈ Finset.range q, ∀ i,
      nativeLift a i = apexGuard w a * oldSlot a i)
    (liftZero : ∀ a ∈ Finset.range q, ∀ i, zeroLift a i = 0) :
    composedCertificate (q := q) (apexCoverage q w) Q nativeLift = 1 ∧
    composedCertificate (q := q) 0 Q zeroLift = 0 := by
  constructor
  · have hrow : ∀ a ∈ Finset.range q,
        (∑ i : ι, Q a i * nativeLift a i) = apexGuard w a := by
      intro a ha
      calc
        (∑ i : ι, Q a i * nativeLift a i) =
            ∑ i : ι, Q a i * (apexGuard w a * oldSlot a i) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [liftNative a ha i]
        _ = apexGuard w a * (∑ i : ι, Q a i * oldSlot a i) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = apexGuard w a := by rw [oldCertificate a ha]; simp
    have hsum :
        (∑ a ∈ Finset.range q, ∑ i : ι, Q a i * nativeLift a i) =
          guardSum q w := by
      unfold guardSum
      apply Finset.sum_congr rfl
      intro a ha
      exact hrow a ha
    calc
      composedCertificate (q := q) (apexCoverage q w) Q nativeLift =
          apexCoverage q w + guardSum q w := by
            unfold composedCertificate
            rw [hsum]
      _ = 1 := guard_identity q w
  · unfold composedCertificate
    simp only [zero_add]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro i hi
    rw [liftZero a ha i]
    simp

end P06ApexGuardComposition

section RootSolution
open P06ApexGuardComposition

/-- Guard identity and linear old-certificate composition for one generic
finite-color step. The old identity and native/zero source-lift contracts are
explicit hypotheses; this is not a full graph-recursion or size theorem. -/
theorem solution {q : Nat} {ι : Type} [Fintype ι]
    (w : Nat → P) (Q oldSlot nativeLift zeroLift : Nat → ι → P)
    (oldCertificate : ∀ a ∈ Finset.range q,
      (∑ i : ι, Q a i * oldSlot a i) = 1)
    (liftNative : ∀ a ∈ Finset.range q, ∀ i,
      nativeLift a i = apexGuard w a * oldSlot a i)
    (liftZero : ∀ a ∈ Finset.range q, ∀ i, zeroLift a i = 0) :
    apexCoverage q w + guardSum q w = 1 ∧
    (composedCertificate (q := q) (apexCoverage q w) Q nativeLift = 1 ∧
      composedCertificate (q := q) 0 Q zeroLift = 0) := by
  exact ⟨P06ApexGuardComposition.guard_identity q w,
    P06ApexGuardComposition.guarded_reuse w Q oldSlot nativeLift zeroLift
      oldCertificate liftNative liftZero⟩

/-- Concrete arbitrary-index checks, including more than eleven independent
coordinate indices. -/
example (w : Nat → P) : apexCoverage 0 w + guardSum 0 w = 1 := by
  exact P06ApexGuardComposition.guard_identity 0 w

example (w : Nat → P) : apexCoverage 1 w + guardSum 1 w = 1 := by
  exact P06ApexGuardComposition.guard_identity 1 w

example : apexCoverage 12 (fun i => MvPolynomial.X (2 * i)) +
    guardSum 12 (fun i => MvPolynomial.X (2 * i)) = 1 := by
  exact P06ApexGuardComposition.guard_identity 12
    (fun i => MvPolynomial.X (2 * i))

end RootSolution
#check _root_.solution
#print axioms _root_.solution
end
