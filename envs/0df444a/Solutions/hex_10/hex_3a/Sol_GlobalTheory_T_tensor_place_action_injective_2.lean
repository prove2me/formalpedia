-- Prove2me | solution 2 for GlobalTheory.T.tensor_place_action_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:02:26.112359+00:00
-- url     : https://prove2.me/submissions/e925fccc-2ee0-489a-971c-5329c58b056f

import Mathlib
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjective
import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_53.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjectiveStatement
import Theorems.hex_47.hex_2b.Thm_GlobalTheory_FactorKernel_atPl_noCommonKernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : Type) [AddCommGroup V] [Module ℂ V] (J : Type)
    (L : J → Module.End ℂ V) (w₀ : ι), (∀ v : V, (∀ j, L j v = 0) → v = 0) →
    ∀ T : ⨂[ℂ] _ : ι, V, (∀ j, GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w₀ (L j) T = 0) → T = 0 := by
  first | exact @GlobalTheory.FactorKernel.atPl_noCommonKernel | exact GlobalTheory.FactorKernel.atPl_noCommonKernel | (intros; apply GlobalTheory.FactorKernel.atPl_noCommonKernel <;> assumption)
end _root_.GlobalTheory.T
