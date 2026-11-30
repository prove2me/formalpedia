-- Prove2me | Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
-- name    : ColomboGeneralK2_OddOrderedChamber
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:31:23.523992+00:00
-- url     : https://prove2.me/theorems/fa5db3ab-5ffe-5f5d-9cb7-0387c1a38145
-- title:
--   Odd Ordered Chamber
-- statement:
--   Definitions and structural lemmas for Odd Ordered Chamber, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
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
abbrev tupleVolume (m : Nat) : Measure (Fin m → Real) :=
  Measure.pi fun _ : Fin m ↦ (volume : Measure Real)
instance tuplePermSMul (m : Nat) (I : Type*) :
    SMul (Equiv.Perm (Fin m)) (Fin m → I) :=
  ⟨fun σ t ↦ t ∘ σ.symm⟩
@[simp]
theorem tuplePerm_smul_apply {m : Nat} {I : Type*}
    (σ : Equiv.Perm (Fin m)) (t : Fin m → I) (i : Fin m) :
    (σ • t) i = t (σ.symm i) :=
  rfl
instance tuplePermMulAction (m : Nat) (I : Type*) :
    MulAction (Equiv.Perm (Fin m)) (Fin m → I) where
  one_smul t := by
    funext i
    change t ((1 : Equiv.Perm (Fin m)).symm i) = t i
    have hsymm : (1 : Equiv.Perm (Fin m)).symm = 1 := inv_one
    rw [hsymm]
    rfl
  mul_smul σ τ t := by
    funext i
    change t ((σ * τ).symm i) = t (τ.symm (σ.symm i))
    have hsymm : (σ * τ).symm = τ.symm * σ.symm := by
      change (σ * τ)⁻¹ = τ⁻¹ * σ⁻¹
      exact mul_inv_rev σ τ
    rw [hsymm, Equiv.Perm.mul_apply]
theorem tuplePerm_measurePreserving {m : Nat} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun t : Fin m → Real ↦ σ • t)
      (tupleVolume m) (tupleVolume m) := by
  have hfun : (fun t : Fin m → Real ↦ σ • t) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ Real) σ) := by
    funext t i
    change t (σ.symm i) =
      Equiv.piCongrLeft (fun _ : Fin m ↦ Real) σ t i
    rw [Equiv.piCongrLeft_apply]
    simp only [eq_rec_constant]
  rw [hfun]
  exact measurePreserving_piCongrLeft
    (fun _ : Fin m ↦ (volume : Measure Real)) σ
instance tuplePermMeasurableConstSMul (m : Nat) :
    MeasurableConstSMul (Equiv.Perm (Fin m)) (Fin m → Real) :=
  ⟨fun σ ↦ (tuplePerm_measurePreserving σ).measurable⟩
instance tuplePermInvariantMeasure (m : Nat) :
    SMulInvariantMeasure (Equiv.Perm (Fin m)) (Fin m → Real)
      (tupleVolume m) :=
  ⟨fun σ s hs ↦ by
    let h := tuplePerm_measurePreserving σ
    calc
      tupleVolume m ((fun t : Fin m → Real ↦ σ • t) ⁻¹' s) =
          Measure.map (fun t : Fin m → Real ↦ σ • t)
            (tupleVolume m) s := (Measure.map_apply h.measurable hs).symm
      _ = tupleVolume m s := by rw [h.map_eq]⟩
def coordinateDifference {m : Nat} (i j : Fin m) :
    (Fin m → Real) →ₗ[Real] Real :=
  (LinearMap.proj i : (Fin m → Real) →ₗ[Real] Real) - LinearMap.proj j
end
end ColomboGeneralK2.Odd


