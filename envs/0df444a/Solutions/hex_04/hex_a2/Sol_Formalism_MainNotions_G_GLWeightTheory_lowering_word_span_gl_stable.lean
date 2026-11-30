-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.lowering_word_span_gl_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:46:39.521463+00:00
-- url     : https://prove2.me/submissions/c8a8b7b6-c88d-4077-879e-c13f3631fa5d

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
import Theorems.hex_31.hex_7a.Thm_Formalism_MainNotions_G_GLWeightTheory_lowering_word_span_operator_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) {mu : Fin n → ℤ} {v : V} (hv : IsHWV E mu v)
    (c d : Fin n) : ∀ y ∈ loweringWordSpan E v, E c d y ∈ loweringWordSpan E v := by
  intro y hy
  have key : loweringWordSpan E v ≤ (loweringWordSpan E v).comap (E c d) := by
    unfold loweringWordSpan
    rw [Submodule.span_le]
    rintro x ⟨u, hu, rfl⟩
    exact lowering_word_span_operator_mem hE hv hu c d
  exact key hy
end Formalism.MainNotions.G.GLWeightTheory
