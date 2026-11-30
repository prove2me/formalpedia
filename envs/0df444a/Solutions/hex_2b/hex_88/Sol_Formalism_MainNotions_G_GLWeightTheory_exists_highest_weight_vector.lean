-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.exists_highest_weight_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:00:24.622242+00:00
-- url     : https://prove2.me/submissions/b898a6a8-b1bc-4fc6-a69c-bd694229ee91

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_3e.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableUnderOperators
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable
import Theorems.hex_ac.hex_9c.Thm_Formalism_MainNotions_G_GLWeightTheory_nonzero_weight_mem_support
import Theorems.hex_a1.hex_8a.Thm_Formalism_MainNotions_G_GLWeightTheory_stable_subspace_has_weight_vector
import Theorems.hex_c2.hex_68.Thm_Formalism_MainNotions_G_GLWeightTheory_raising_shifts_weight_by_root
import Theorems.hex_3b.hex_3b.Thm_Formalism_MainNotions_G_GLWeightTheory_weightHeight_add_root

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
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V)
    (hrel : ∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0))
    (t : Finset (Fin n → ℤ)) (ht : (⊤ : Submodule K V) ≤ ⨆ mu ∈ t, weightSp E mu) (U : Submodule K V)
    (hU : ∀ a b, ∀ x ∈ U, E a b x ∈ U) (hne : U ≠ ⊥) : ∃ mu, ∃ x ∈ U, IsHWV E mu x := by
  classical
  have hT : (t.filter (fun mu => ∃ x ∈ U, x ≠ 0 ∧ x ∈ weightSp E mu)).Nonempty := by
    obtain ⟨mu, hmu, h⟩ := stable_subspace_has_weight_vector E t ht U (fun a => hU a a) hne
    exact ⟨mu, Finset.mem_filter.2 ⟨hmu, h⟩⟩
  obtain ⟨mu, hmu, hmin⟩ := Finset.exists_min_image _ weightHeight hT
  obtain ⟨_, x, hxU, hx0, hxw⟩ := Finset.mem_filter.1 hmu
  refine ⟨mu, x, hxU, hx0, hxw, fun a b hab => ?_⟩
  by_contra hy
  have hw := raising_shifts_weight_by_root E hrel (ne_of_lt hab) hxw
  have hin := nonzero_weight_mem_support E t ht hw hy
  have h1 := hmin _ (Finset.mem_filter.2 ⟨hin, _, hU a b x hxU, hy, hw⟩)
  rw [weightHeight_add_root] at h1
  have h2 : ((a : ℕ) : ℤ) < ((b : ℕ) : ℤ) := by exact_mod_cast hab
  omega
end Formalism.MainNotions.G.GLWeightTheory
