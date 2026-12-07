-- Prove2me | solution 1 for GlobalTheory.T.stabilizer_normalized_haar_restricted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:36.504764+00:00
-- url     : https://prove2.me/submissions/3728ef4d-2787-4229-b064-8a2e02207c71

import Mathlib
import Definitions.hex_21.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerNormalizedHaarRestricted
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_78.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerNormalizedHaarRestrictedStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e6.hex_17.Thm_GlobalTheory_ThK_ConeEuler_CompIntegral_integral_components


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {n r s : ℕ} {X : Spc F E n}, B.IsGood σ → X.IsHerm σ B r s →
    ∀ {K : Subgroup (UA σ X.J)}, IsStab B K →
    ∀ (μK : Measure K), μK.IsHaarMeasure →
    ∀ (μKI : Measure (KAt K (evI F))), IsNormK K (evI F) μKI →
    ∀ (μKv : ∀ v : Pl F, Measure (KAt K (evFin F v))), (∀ v, IsNormK K (evFin F v) (μKv v)) →
    ∃ κK : ℝ, 0 < κK ∧ ∀ (T : Finset (Pl F)) (a : UA σ X.J → ℂ) (b : Pl F → UA σ X.J → ℂ),
      Integrable (fun k : KAt K (evI F) => a k.1) μKI →
      (∀ v ∈ T, Integrable (fun k : KAt K (evFin F v) => b v k.1) (μKv v)) →
      Integrable (fun k : K => a (compArch σ X.J k.1) * ∏ v ∈ T, b v (compAt σ X.J v k.1)) μK ∧
      ∫ k : K, a (compArch σ X.J k.1) * ∏ v ∈ T, b v (compAt σ X.J v k.1) ∂μK =
        κK * (∫ k : KAt K (evI F), a k.1 ∂μKI) * ∏ v ∈ T, ∫ k : KAt K (evFin F v), b v k.1 ∂(μKv v) := by
  first | exact @GlobalTheory.ThK.ConeEuler.CompIntegral.integral_components | exact GlobalTheory.ThK.ConeEuler.CompIntegral.integral_components | (intros; apply GlobalTheory.ThK.ConeEuler.CompIntegral.integral_components <;> assumption)
end _root_.GlobalTheory.T
