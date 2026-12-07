-- Prove2me | solution 1 for GlobalTheory.T.integrableOn_sq_fundamental_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:25:03.727204+00:00
-- url     : https://prove2.me/submissions/baf4fdb3-cdfb-48f6-a85c-7e0639f6bee3

import Mathlib
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_14.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomainStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_ThK_SquareIntegrability_isSqInt_transport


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
    (hσ : ∀ x, σ (σ x) = x) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (c : E) (hc : c ≠ 0)
    (φ : GAd σ (c • J.map σ) → ℂ), IsSqInt σ (c • J.map σ) φ →
    ∀ (μ : Measure (UA σ J)) (𝓕 : Set (UA σ J)), μ.IsHaarMeasure → IsFundamentalDomain (ratU σ J) 𝓕 μ →
      IntegrableOn (fun h => ‖φ (toGAd hσ J hc h)‖ ^ 2) 𝓕 μ := by
  first | exact @GlobalTheory.ThK.SquareIntegrability.isSqInt_transport | exact GlobalTheory.ThK.SquareIntegrability.isSqInt_transport | (intros; apply GlobalTheory.ThK.SquareIntegrability.isSqInt_transport <;> assumption)
end _root_.GlobalTheory.T
