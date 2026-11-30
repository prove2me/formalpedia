-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.generatedSubmodule_isStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:51:34.549152+00:00
-- url     : https://prove2.me/submissions/44021b4c-83bd-4ad7-a064-dc88854dac2c

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
import Theorems.hex_13.hex_42.Thm_Formalism_MainNotions_G_GLWeightTheory_operator_mem_envelopingMonoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (x : V) : IsStableUnderOperators E (generatedSubmodule E x) := by
  intro a b y hy
  have : (generatedSubmodule E x).map (E a b) ≤ generatedSubmodule E x := by
    rw [generatedSubmodule, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨E a b * u, (Umon E).mul_mem (operator_mem_envelopingMonoid E a b) hu, rfl⟩
  exact this (Submodule.mem_map_of_mem hy)
end Formalism.MainNotions.G.GLWeightTheory
