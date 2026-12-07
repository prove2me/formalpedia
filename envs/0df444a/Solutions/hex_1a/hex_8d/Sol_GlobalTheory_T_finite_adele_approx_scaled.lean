-- Prove2me | solution 1 for GlobalTheory.T.finite_adele_approx_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:51:39.572005+00:00
-- url     : https://prove2.me/submissions/6f135adb-db85-4e04-92d4-61d92ae6487e

import Mathlib
import Definitions.hex_9b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleApproxScaled
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleApproxScaledStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_1c.hex_37.Thm_GlobalTheory_EvAdm_exists_rational_rep_scaledInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (a : F), a ≠ 0 →
    ∀ r : κ → FiniteAdeleRing (𝓞 F) F, ∃ ξ : κ → F,
      r - (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ i)) ∈ GlobalTheory.EvAdm.scaledInt F κ a := by
  first | exact @GlobalTheory.EvAdm.exists_rational_rep_scaledInt | exact GlobalTheory.EvAdm.exists_rational_rep_scaledInt | (intros; apply GlobalTheory.EvAdm.exists_rational_rep_scaledInt <;> assumption)
end _root_.GlobalTheory.T
