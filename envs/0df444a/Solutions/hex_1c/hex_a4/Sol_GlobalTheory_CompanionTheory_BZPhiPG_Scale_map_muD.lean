-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Scale.map_muD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:01:56.056363+00:00
-- url     : https://prove2.me/submissions/180decca-2b7d-4867-8aeb-357bed82d023

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulVecOfMemTD
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableRangeOneDetUnitElementary
import Definitions.hex_58.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureAdditiveAutomorphismScale
import Definitions.hex_55.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLinearChangeModulus
import Theorems.hex_cd.hex_dd.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Scale_sr1_field
import Theorems.hex_fc.hex_42.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Scale_isAddHaar_muD
import Theorems.hex_13.hex_2a.Thm_GlobalTheory_HaarLin_Gauss_mem_TD_of_isUnit_det
import Theorems.hex_99.hex_0d.Thm_GlobalTheory_HaarLin_map_mulVec_of_mem_TD
import Theorems.hex_38.hex_99.Thm_GlobalTheory_HaarScaleMatrix_secondCountable_of_localField
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Scale
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.Scale
theorem _root_.solution (t : ℕ) (A : GL (Fin t) k) :
    @Measure.map _ _ (_root_.borel _) (_root_.borel _) (fun d : Fin t → k => (A⁻¹ : GL (Fin t) k).val *ᵥ d) (muD k t) =
      (distribHaarChar k (Matrix.GeneralLinearGroup.det A)) • muD k t := by
  haveI : SecondCountableTopology k := GlobalTheory.HaarScaleMatrix.secondCountable_of_localField k
  have h := GlobalTheory.HaarLin.map_mulVec_of_mem_TD k (Fin t) (A⁻¹ : GL (Fin t) k).val
    (GlobalTheory.HaarLin.Gauss.mem_TD_of_isUnit_det k (sr1_field k) (Fin t) _
      (Matrix.GeneralLinearGroup.det (A⁻¹ : GL (Fin t) k)).isUnit)
    (Matrix.GeneralLinearGroup.det (A⁻¹ : GL (Fin t) k)) rfl (muD k t) (isAddHaar_muD t)
  rw [h, map_inv, map_inv, inv_inv]
end GlobalTheory.CompanionTheory.BZPhiPG.Scale
