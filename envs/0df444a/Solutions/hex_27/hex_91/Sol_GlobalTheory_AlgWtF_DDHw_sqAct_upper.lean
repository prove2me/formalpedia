-- Prove2me | solution 1 for GlobalTheory.AlgWtF.DDHw.sqAct_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:44:59.50693+00:00
-- url     : https://prove2.me/submissions/842b0590-67ee-499b-a584-3dd9fffa5ff3

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Theorems.hex_92.hex_11.Thm_GlobalTheory_AlgWtF_DDHw_sqAct_unitri
import Theorems.hex_bb.hex_d5.Thm_GlobalTheory_AlgWtF_DDHw_sqAct_diag
import Theorems.hex_7f.hex_3d.Thm_GlobalTheory_AlgWtF_DDHw_sqAct_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
open GlobalTheory GlobalTheory.AlgWtF GlobalTheory.AlgWtF.DDHw
variable (K : Type) [Field K]
namespace GlobalTheory.AlgWtF.DDHw
theorem _root_.solution (n : ℕ) (mu : DomWeight n) (B : GL (Fin n) K)
    (hB : (B : Matrix (Fin n) (Fin n) K).BlockTriangular id) :
    sqAct K n mu B (extremal K n mu) = (∏ i, (B : Matrix (Fin n) (Fin n) K) i i ^ mu.w i) • extremal K n mu := by
  have hdet : (B : Matrix (Fin n) (Fin n) K).det = ∏ i, (B : Matrix (Fin n) (Fin n) K) i i :=
    Matrix.det_of_isUpperTriangular hB
  have hne0 : (B : Matrix (Fin n) (Fin n) K).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det B).ne_zero
  have hne : ∀ i, (B : Matrix (Fin n) (Fin n) K) i i ≠ 0 := by
    rw [hdet] at hne0
    exact fun i => (Finset.prod_ne_zero_iff.1 hne0) i (Finset.mem_univ i)
  set t : Fin n → Kˣ := fun i => Units.mk0 _ (hne i) with ht
  set U : GL (Fin n) K := (diagGL K n t)⁻¹ * B with hU
  have hBU : B = diagGL K n t * U := by rw [hU, mul_inv_cancel_left]
  have hUe : ∀ i j, (U : Matrix (Fin n) (Fin n) K) i j = ((t i)⁻¹ : Kˣ) * (B : Matrix (Fin n) (Fin n) K) i j := by
    intro i j
    have : ((diagGL K n t)⁻¹ : GL (Fin n) K).val = Matrix.diagonal fun a => (((t a)⁻¹ : Kˣ) : K) := rfl
    rw [hU, Units.val_mul, this, Matrix.diagonal_mul]
  conv_lhs => rw [hBU]
  rw [sqAct_mul, sqAct_unitri K n mu U (fun i j hij => by rw [hUe, hB hij, mul_zero])
    (fun i => by rw [hUe, ht, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ (hne i)]), sqAct_diag]
  congr 1
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, ht, Units.val_mk0]
end GlobalTheory.AlgWtF.DDHw
