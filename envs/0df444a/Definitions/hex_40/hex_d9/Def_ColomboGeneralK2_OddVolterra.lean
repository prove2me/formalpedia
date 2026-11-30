-- Prove2me | Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
-- name    : ColomboGeneralK2_OddVolterra
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:50:51.003076+00:00
-- url     : https://prove2.me/theorems/40d9c905-974d-4c2c-a40e-200a5130fbdb
-- title:
--   Odd Volterra
-- statement:
--   Definitions and structural lemmas for Odd Volterra, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_dd.hex_82.Thm_ColomboGeneralK2_Odd_coordinateDifference_apply
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_62.hex_8c.Thm_ColomboGeneralK2_Odd_splitDet_self
import Theorems.hex_2f.hex_47.Thm_ColomboGeneralK2_Odd_splitMatrix_self
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_7b.hex_5a.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_one
import Theorems.hex_1d.hex_00.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_three
import Theorems.hex_c9.hex_51.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_two
import Theorems.hex_ce.hex_a2.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_left
import Theorems.hex_bf.hex_bd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_right
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_a5.hex_86.Thm_ColomboGeneralK2_pairColumnEquiv_left_val
import Theorems.hex_9c.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_right_val
import Theorems.hex_76.hex_79.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_left
import Theorems.hex_72.hex_10.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_right
import Theorems.hex_77.hex_5e.Thm_ColomboGeneralK2_perfectShufflePerm_sign_one
import Theorems.hex_87.hex_43.Thm_ColomboGeneralK2_perfectShufflePerm_sign_three
import Theorems.hex_c9.hex_67.Thm_ColomboGeneralK2_perfectShufflePerm_sign_two
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_ec.hex_eb.Thm_ColomboGeneralK2_sumSideEquiv_inl
import Theorems.hex_9b.hex_41.Thm_ColomboGeneralK2_sumSideEquiv_inr
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.coordinateDifference_apply
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splitDet_self
attribute [local simp] ColomboGeneralK2.Odd.splitMatrix_self
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_one
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_three
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_two
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_left
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_right
attribute [local simp] ColomboGeneralK2.naturalFinsetShuffle_sign
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_left_val
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_right_val
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_left
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_right
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_one
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_three
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_two
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inl
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inr


set_option autoImplicit true
namespace ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
def strictStep (a s : Real) : Real :=
  if a < s then 1 else 0
@[simp]
theorem strictStep_of_lt {a s : Real} (h : a < s) : strictStep a s = 1 := by
  simp [strictStep, h]
@[simp]
theorem strictStep_of_le {a s : Real} (h : s ≤ a) : strictStep a s = 0 := by
  simp [strictStep, not_lt.mpr h]
def leftStepMatrix {m : Nat} (a s : Fin m → Real) : Matrix (Fin m) (Fin m) Real :=
  fun i j ↦ strictStep (a i) (s j)
def rightStepMatrix {m : Nat} (u b : Fin m → Real) : Matrix (Fin m) (Fin m) Real :=
  (leftStepMatrix u b).transpose
def leftStepDet {m : Nat} (a s : Fin m → Real) : Real :=
  (leftStepMatrix a s).det
def rightStepDet {m : Nat} (u b : Fin m → Real) : Real :=
  (rightStepMatrix u b).det
@[simp]
theorem rightStepDet_eq_leftStepDet {m : Nat} (u b : Fin m → Real) :
    rightStepDet u b = leftStepDet u b := by
  simp [rightStepDet, rightStepMatrix, leftStepDet]
def volterraColumnKernel {m : Nat} (q : Nat) (x : Fin (2 * m) → Real)
    (s u : Fin m → Real) :
    (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → Real → Real :=
  fun row col t ↦
    match col with
    | Sum.inl j =>
        truncPow q (t - x (groupedColumnEquiv m row)) * strictStep t (s j)
    | Sum.inr j =>
        truncPow q (x (groupedColumnEquiv m row) - t) * strictStep (u j) t
def labelledVolterraMatrix {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u a b : Fin m → Real) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) Real :=
  fun row col ↦
    match col with
    | Sum.inl j =>
        truncPow q (a j - x (groupedColumnEquiv m row)) * strictStep (a j) (s j)
    | Sum.inr j =>
        truncPow q (x (groupedColumnEquiv m row) - b j) * strictStep (u j) (b j)
def labelledVolterraDet {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u a b : Fin m → Real) : Real :=
  (labelledVolterraMatrix q x s u a b).det
instance pairTuplePermSMul (m : Nat) :
    SMul (Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
      ((Fin m → Real) × (Fin m → Real)) :=
  ⟨fun g z ↦ (g.1 • z.1, g.2 • z.2)⟩
instance pairTuplePermMulAction (m : Nat) :
    MulAction (Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
      ((Fin m → Real) × (Fin m → Real)) where
  one_smul z := by
    change (((1 : Equiv.Perm (Fin m)) • z.1),
      ((1 : Equiv.Perm (Fin m)) • z.2)) = z
    simp
  mul_smul g h z := by
    change (((g.1 * h.1) • z.1), ((g.2 * h.2) • z.2)) =
      (g.1 • (h.1 • z.1), g.2 • (h.2 • z.2))
    rw [mul_smul, mul_smul]
theorem pairTuplePerm_measurePreserving {m : Nat}
    (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :
    MeasurePreserving
      (fun z : (Fin m → Real) × (Fin m → Real) ↦ g • z)
      ((tupleVolume m).prod (tupleVolume m))
      ((tupleVolume m).prod (tupleVolume m)) := by
  have heq : Prod.map (fun t : Fin m → Real ↦ g.1 • t) (fun t : Fin m → Real ↦ g.2 • t) =
      fun z : (Fin m → Real) × (Fin m → Real) ↦ g • z := by
    funext ⟨a, b⟩
    rfl
  rw [← heq]
  exact (tuplePerm_measurePreserving g.1).prod (tuplePerm_measurePreserving g.2)
instance pairTuplePermMeasurableConstSMul (m : Nat) :
    MeasurableConstSMul (Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
      ((Fin m → Real) × (Fin m → Real)) :=
  ⟨fun g ↦ (pairTuplePerm_measurePreserving g).measurable⟩
instance pairTuplePermInvariantMeasure (m : Nat) :
    SMulInvariantMeasure
      (Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
      ((Fin m → Real) × (Fin m → Real))
      ((tupleVolume m).prod (tupleVolume m)) :=
  ⟨fun g s hs ↦ by
    let h := pairTuplePerm_measurePreserving g
    calc
      ((tupleVolume m).prod (tupleVolume m))
          ((fun z : (Fin m → Real) × (Fin m → Real) ↦ g • z) ⁻¹' s) =
          Measure.map
            (fun z : (Fin m → Real) × (Fin m → Real) ↦ g • z)
            ((tupleVolume m).prod (tupleVolume m)) s :=
        (Measure.map_apply h.measurable hs).symm
      _ = ((tupleVolume m).prod (tupleVolume m)) s := by rw [h.map_eq]⟩
def volterraIntegrand {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real)
    (z : (Fin m → Real) × (Fin m → Real)) : Real :=
  splitDet q x z.1 z.2 * leftStepDet z.1 s * rightStepDet u z.2
end
end ColomboGeneralK2.Odd


