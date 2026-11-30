-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_SpreadStep_proof_412f4bbdedca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:45:17.645228+00:00
-- url     : https://prove2.me/submissions/f22e63be-72e1-44f2-825f-947d4b71e6a2

import Mathlib
import Definitions.hex_c3.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadStep
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_1f.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadStep
import Theorems.hex_2c.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
namespace GroundTheory.Heights₂.Heights.Model
namespace SpreadStep
theorem _root_.solution (h₁ : SpreadIsoLoc.Statement) (h₂ : SpreadGlue.Statement) :
    SpreadStep.Statement := by
  intro X f _ _ p E W₁ W₂ ⟨E₁, hE₁, ⟨α₁⟩⟩ ⟨E₂, hE₂, ⟨α₂⟩⟩
  obtain ⟨m, -, hmp, ψ, hψ⟩ := h₁ X f p (W₁ ⊓ W₂) _ _
    (hE₁.pullback_of_isOpenImmersion _) (hE₂.pullback_of_isOpenImmersion _)
    (overlapIso f (ZLoc p) E α₁ α₂)
  have hV : Set.range (baseChangeMap f (ZLoc p)) ⊆ Set.range (invOpen f m).ι :=
    range_baseChangeMap_subset f _ m (isUnit_intCast_zLoc p m (by exact_mod_cast hmp))
  refine ⟨(W₁ ⊔ W₂) ⊓ invOpen f m, ?_, h₂ X f (ZLoc p) E W₁ W₂ E₁ E₂ hE₁ hE₂ α₁ α₂ _ hV ψ hψ⟩
  intro y hy
  have hyV : (baseChangeMap f (ZLoc p)).base y ∈ invOpen f m := by
    have := hV ⟨y, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  refine ⟨?_, hyV⟩
  rcases hy with hy | hy
  · exact Or.inl hy
  · exact Or.inr hy
end SpreadStep
end GroundTheory.Heights₂.Heights.Model
