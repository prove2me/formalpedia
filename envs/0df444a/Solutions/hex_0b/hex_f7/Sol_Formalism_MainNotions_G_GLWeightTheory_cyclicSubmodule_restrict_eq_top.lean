-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.cyclicSubmodule_restrict_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:48:05.877599+00:00
-- url     : https://prove2.me/submissions/2a3a7b7a-95d5-47a3-8f66-07abdd9126fa

import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
import Theorems.hex_19.hex_22.Thm_Formalism_MainNotions_G_GLWeightTheory_envelopingMonoid_restrict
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (v : V) (hL : IsSubrepresentation E (cyclicSubmodule E v)) :
    cyclicSubmodule (restrictRepresentation E _ hL) (⟨v, self_mem_cyclicSubmodule E v⟩ : cyclicSubmodule E v) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨x, hx⟩ -
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨uL, huL, hL'⟩ := envelopingMonoid_restrict E _ hL hu
    have heq : (⟨u v, Submodule.subset_span ⟨u, hu, rfl⟩⟩ : cyclicSubmodule E v) = uL ⟨v, self_mem_cyclicSubmodule E v⟩ :=
      Subtype.ext (hL' ⟨v, self_mem_cyclicSubmodule E v⟩).symm
    rw [heq]
    exact Submodule.subset_span ⟨uL, huL, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add y z hy hz ihy ihz =>
    have := Submodule.add_mem _ ihy ihz
    exact this
  | smul c y hy ihy =>
    have := Submodule.smul_mem _ c ihy
    exact this
end Formalism.MainNotions.G.GLWeightTheory
