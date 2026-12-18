-- Prove2me | solution 1 for GlobalTheory.T.exists_nonzero_theta_lift_so_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:56:41.306907+00:00
-- url     : https://prove2.me/submissions/2eff21af-1c15-401f-ae8a-35b833d45951

import Mathlib
import Definitions.hex_a6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaLiftSoType
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaLiftSoTypeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_17.hex_f7.Thm_GlobalTheory_ThK_exists_so_integral_ne_zero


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → G.q = 0 → ∀ Φ' ∈ PolData B G.M', G.M'.I om' Φ' ≠ 0 →
    ∃ Φ'' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, G.M'.I om' Φ'' ≠ 0 := by
  first | exact @GlobalTheory.ThK.exists_so_integral_ne_zero | exact GlobalTheory.ThK.exists_so_integral_ne_zero | (intros; apply GlobalTheory.ThK.exists_so_integral_ne_zero <;> assumption)
end _root_.GlobalTheory.T
