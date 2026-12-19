-- Prove2me | solution 1 for P06_MycielskiGraphFamilyResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T00:12:09.351796+00:00
-- url     : https://prove2.me/submissions/15da6c4f-b66a-4d58-afe4-8626557cacf5

import Definitions.hex_dd.hex_dc.Def_P06_MycielskiGraphFamilyModel
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

noncomputable section
namespace P06MycielskiGraphFamily

local instance : CharP P 2 :=
  charP_of_injective_algebraMap
    (R := ZMod 2) (A := P) (MvPolynomial.C_injective Nat (ZMod 2)) 2

theorem apex_partition (q : Nat) (w : Nat → P) :
    apexCoverage q w + guardSum q w = 1 := by
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  induction q with
  | zero => simp [apexCoverage, guardSum]
  | succ q ih =>
      have hguard : guardSum (q + 1) w = guardSum q w + apexGuard w q := by
        unfold guardSum
        rw [Finset.sum_range_succ]
      rw [apexCoverage, Finset.prod_range_succ, hguard]
      calc
        apexCoverage q w * (1 + w q) +
            (guardSum q w + apexGuard w q) =
            (apexCoverage q w + guardSum q w) +
              apexCoverage q w * w q + w q * apexCoverage q w := by
                simp [apexGuard, guardPrefix, apexCoverage]
                ring
        _ = 1 + apexCoverage q w * w q + w q * apexCoverage q w := by rw [ih]
        _ = 1 := by
          ring_nf
          rw [htwo]
          simp

/-- A conditional certificate transfer whose target source slots are those of
the actual constructed graph `mycielskiGraph G`. The remaining graph-specific
step is to prove `nativeTransfer` from the concrete recoloring lifts. -/
theorem mycielski_slot_transfer_step {V : Type} [Fintype V]
    (G : SimpleGraph V) {q : Nat} (w : Nat → P)
    (oldQ oldClause : Nat → Slot G q → P)
    (newQ newClause zeroClause :
      Nat → Slot (mycielskiGraph G) (q + 1) → P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot G q, oldQ a i * oldClause a i) = 1)
    (nativeTransfer : ∀ a ∈ Finset.range (q + 1),
      (∑ j : Slot (mycielskiGraph G) (q + 1),
        newQ a j * newClause a j) =
        apexGuard w a *
          (∑ i : Slot G q, oldQ a i * oldClause a i))
    (zeroLift : ∀ a ∈ Finset.range (q + 1), ∀ j,
      zeroClause a j = 0) :
    apexCoverage (q + 1) w + guardSum (q + 1) w = 1 ∧
      (composedCertificate (q := q + 1) (apexCoverage (q + 1) w)
        newQ newClause = 1 ∧
       composedCertificate (q := q + 1) 0 newQ zeroClause = 0) := by
  have hsum :
      (∑ a ∈ Finset.range (q + 1),
        ∑ j : Slot (mycielskiGraph G) (q + 1),
          newQ a j * newClause a j) = guardSum (q + 1) w := by
    unfold guardSum
    apply Finset.sum_congr rfl
    intro a ha
    rw [nativeTransfer a ha, oldCertificate a ha]
    simp
  constructor
  · exact apex_partition (q + 1) w
  constructor
  · calc
      composedCertificate (q := q + 1) (apexCoverage (q + 1) w)
          newQ newClause = apexCoverage (q + 1) w + guardSum (q + 1) w := by
            unfold composedCertificate
            rw [hsum]
      _ = 1 := apex_partition (q + 1) w
  · unfold composedCertificate
    simp only [zero_add]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro j hj
    rw [zeroLift a ha j]
    simp

end P06MycielskiGraphFamily

/-- Publisher entry point: conditional transfer from `G` to `mycielskiGraph G`. -/
theorem solution {V : Type} [Fintype V] (G : SimpleGraph V) {q : Nat}
    (w : Nat → P06MycielskiGraphFamily.P)
    (oldQ oldClause :
      Nat → P06MycielskiGraphFamily.Slot G q → P06MycielskiGraphFamily.P)
    (newQ newClause zeroClause :
      Nat →
        P06MycielskiGraphFamily.Slot
          (P06MycielskiGraphFamily.mycielskiGraph G) (q + 1) →
          P06MycielskiGraphFamily.P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : P06MycielskiGraphFamily.Slot G q,
        oldQ a i * oldClause a i) = 1)
    (nativeTransfer : ∀ a ∈ Finset.range (q + 1),
      (∑ j :
          P06MycielskiGraphFamily.Slot
            (P06MycielskiGraphFamily.mycielskiGraph G) (q + 1),
        newQ a j * newClause a j) =
        P06MycielskiGraphFamily.apexGuard w a *
          (∑ i : P06MycielskiGraphFamily.Slot G q,
            oldQ a i * oldClause a i))
    (zeroLift : ∀ a ∈ Finset.range (q + 1), ∀ j,
      zeroClause a j = 0) :
    P06MycielskiGraphFamily.apexCoverage (q + 1) w +
        P06MycielskiGraphFamily.guardSum (q + 1) w = 1 ∧
      (P06MycielskiGraphFamily.composedCertificate
        (q := q + 1) (P06MycielskiGraphFamily.apexCoverage (q + 1) w)
        newQ newClause = 1 ∧
       P06MycielskiGraphFamily.composedCertificate
        (q := q + 1) 0 newQ zeroClause = 0) :=
  P06MycielskiGraphFamily.mycielski_slot_transfer_step G w oldQ oldClause
    newQ newClause zeroClause oldCertificate nativeTransfer zeroLift

#print axioms _root_.solution
