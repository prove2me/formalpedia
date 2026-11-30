-- Prove2me | Definitions.hex_d4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T23:02:42.480703+00:00
-- url     : https://prove2.me/theorems/d472036d-053a-4ea8-a464-99946d2bf273
-- title:
--   Period Datum Curvature Integral Change
-- statement:
--   Definitions and structural lemmas for Period Datum Curvature Integral Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodDatumCurvatureIntegralChange.lean

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_69.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransformStatement
import Definitions.hex_8f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureReframedMetricEqStatement
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEqStatement
import Theorems.hex_d5.hex_8c.Thm_GlobalTheory_T_extMap_comp_extMap
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_2b.hex_1d.Thm_GlobalTheory_TorsionForm_fibMat_mul
import Theorems.hex_02.hex_46.Thm_GlobalTheory_TorsionForm_fibMat_one
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
import Theorems.hex_1a.hex_24.Thm_P2M_GlobalTheory_T_extMap_one__ebe829cfde28
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
namespace GlobalTheory.TorsionForm.HeatConj
theorem frameMap_comp_inv (n : ℕ) {g : ℕ} (D : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit D) :
    frameMap n D ∘L frameMapInv n D = ContinuousLinearMap.id ℂ _ := by
  rw [frameMap, frameMapInv, GlobalTheory.T.extMap_comp_extMap, fibMat_mul, ← conjTranspose_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det D).1 hD), conjTranspose_one, fibMat_one,
    GlobalTheory.T.extMap_one']
theorem frameMapInv_comp (n : ℕ) {g : ℕ} (D : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit D) :
    frameMapInv n D ∘L frameMap n D = ContinuousLinearMap.id ℂ _ := by
  rw [frameMap, frameMapInv, GlobalTheory.T.extMap_comp_extMap, fibMat_mul, ← conjTranspose_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det D).1 hD), conjTranspose_one, fibMat_one,
    GlobalTheory.T.extMap_one']
theorem frameMap_inv_apply (n : ℕ) {g : ℕ} (D : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit D)
    (w : Ext (n + n + g)) : frameMap n D (frameMapInv n D w) = w := by
  simpa using congrArg (fun L => L w) (frameMap_comp_inv n D hD)
theorem frameMapInv_apply (n : ℕ) {g : ℕ} (D : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit D)
    (w : Ext (n + n + g)) : frameMapInv n D (frameMap n D w) = w := by
  simpa using congrArg (fun L => L w) (frameMapInv_comp n D hD)
def frameEquiv (n : ℕ) {g : ℕ} (D : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit D) :
    Ext (n + n + g) ≃L[ℂ] Ext (n + n + g) :=
  ContinuousLinearEquiv.equivOfInverse (frameMap n D) (frameMapInv n D)
    (frameMapInv_apply n D hD) (frameMap_inv_apply n D hD)
end GlobalTheory.TorsionForm.HeatConj
namespace GlobalTheory.TorsionForm.HeatConj
end GlobalTheory.TorsionForm.HeatConj


