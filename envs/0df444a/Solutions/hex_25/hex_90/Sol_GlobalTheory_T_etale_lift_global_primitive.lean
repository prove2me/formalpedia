-- Prove2me | solution 1 for GlobalTheory.T.etale_lift_global_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:59:19.412773+00:00
-- url     : https://prove2.me/submissions/2d53dfca-8e22-48f0-9786-2b87c9dab0db

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLiftGlobalPrimitive
import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_2d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLiftGlobalPrimitiveStatement
import Theorems.hex_86.hex_6e.Thm_GlobalTheory_exists_global_of_isCoveringMap_etale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PrimLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : Set X → (X → ℂ) → Prop),
    (∀ O f, P O f → IsOpen O) →
    (∀ O O' f, P O f → IsOpen O' → O' ⊆ O → P O' f) →
    (∀ O f (c : ℂ), P O f → P O (fun y => f y + c)) →
    (∀ x, ∃ O f, x ∈ O ∧ P O f) →
    IsCoveringMap (GlobalTheory.PrimLift.Etale.proj P) →
    ∃ F : X → ℂ, ∀ x, ∃ O f, x ∈ O ∧ P O f ∧ Set.EqOn F f O := by
  first | exact @GlobalTheory.exists_global_of_isCoveringMap_etale | exact GlobalTheory.exists_global_of_isCoveringMap_etale | (intros; apply GlobalTheory.exists_global_of_isCoveringMap_etale <;> assumption)
end _root_.GlobalTheory.T
