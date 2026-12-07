-- Prove2me | solution 1 for GlobalTheory.T.unitary_to_GAd_inf_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:24:57.701483+00:00
-- url     : https://prove2.me/submissions/8c96bb4e-0479-4991-88cf-c36cb84ba3a1

import Mathlib
import Definitions.hex_30.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToGAdInfPoints
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToGAdInfPointsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7f.hex_fb.Thm_GlobalTheory_ThK_SquareIntegrability_toGAd_mem_infPts_of_uAt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (d : ℕ) (W : Spc F E d) (c : E) (hc : c ≠ 0),
    ∀ g ∈ UAt σ W (evI F), toGAd hσ W.J hc g ∈ infPts σ (c • W.J.map σ) := by
  first | exact @GlobalTheory.ThK.SquareIntegrability.toGAd_mem_infPts_of_uAt | exact GlobalTheory.ThK.SquareIntegrability.toGAd_mem_infPts_of_uAt | (intros; apply GlobalTheory.ThK.SquareIntegrability.toGAd_mem_infPts_of_uAt <;> assumption)
end _root_.GlobalTheory.T
