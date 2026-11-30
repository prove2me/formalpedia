-- Prove2me | Definitions.hex_a6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:50:02.897899+00:00
-- url     : https://prove2.me/theorems/a6066e05-e77e-4f20-86d8-447d000f4454
-- title:
--   Periodic Metric Section Bound
-- statement:
--   Definitions and structural lemmas for Periodic Metric Section Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBound.lean

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainOfIsLat
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFderivApplyEqZeroOfPeriodic
import Definitions.hex_e5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSetIntegralFundamentalDomainEqZero
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTwoImQuadNonneg
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply


set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ScalarAcyc
def perLin {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) : Fl g →ₗ[ℝ] (Fin g → ℂ) where
  toFun := per T
  map_add' x y := by
    have e : (fun i => ((x + y) (Sum.inl i) : ℂ)) =
        (fun i => (x (Sum.inl i) : ℂ)) + fun i => (y (Sum.inl i) : ℂ) := by ext; simp
    simp only [per, e, Matrix.add_vecMul]
    ext i; simp; try ring
  map_smul' r x := by
    have e : (fun i => ((r • x) (Sum.inl i) : ℂ)) = (r : ℂ) • fun i => (x (Sum.inl i) : ℂ) := by
      ext; simp
    simp only [per, e, Matrix.smul_vecMul]
    ext i; simp [Complex.real_smul]; try ring
end GlobalTheory.ScalarAcyc
namespace GlobalTheory.ScalarAcyc
end GlobalTheory.ScalarAcyc


