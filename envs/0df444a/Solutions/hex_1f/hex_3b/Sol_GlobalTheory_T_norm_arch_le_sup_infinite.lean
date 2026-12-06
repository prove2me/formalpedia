-- Prove2me | solution 1 for GlobalTheory.T.norm_arch_le_sup_infinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:09:18.752052+00:00
-- url     : https://prove2.me/submissions/09869dab-215f-4941-8ed1-13736dfdd1ee

import Mathlib
import Definitions.hex_ec.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormArchLeSupInfinite
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_8f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormArchLeSupInfiniteStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_85.hex_db.Thm_GlobalTheory_ThetaDecay_norm_evI_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (a : AF F),
    (∀ w, ‖archAt F w a‖ ≤ ‖evI F a‖) ∧ ∀ B : ℝ, 0 ≤ B → (∀ w, ‖archAt F w a‖ ≤ B) → ‖evI F a‖ ≤ B := by
  first | exact @GlobalTheory.ThetaDecay.norm_evI_sup | exact GlobalTheory.ThetaDecay.norm_evI_sup | (intros; apply GlobalTheory.ThetaDecay.norm_evI_sup <;> assumption)
end _root_.GlobalTheory.T
