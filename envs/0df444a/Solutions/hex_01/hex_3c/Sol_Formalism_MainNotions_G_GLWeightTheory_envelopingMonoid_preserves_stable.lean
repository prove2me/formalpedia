-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.envelopingMonoid_preserves_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:16:21.610438+00:00
-- url     : https://prove2.me/submissions/b2231b0d-ce91-4d8e-b808-6b2f0cefd2a7

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
variable {E}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {T : Submodule K V} (hT : IsStableUnderOperators E T) {u : Module.End K V} (hu : u ∈ Umon E) {x : V}
    (hx : x ∈ T) : u x ∈ T := by
  unfold Umon at hu
  induction hu using Submonoid.closure_induction generalizing x with
  | mem u hu =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hu
    exact hT a b x hx
  | one => exact hx
  | mul u w _ _ ihu ihw => exact ihu (ihw hx)
end Formalism.MainNotions.G.GLWeightTheory
