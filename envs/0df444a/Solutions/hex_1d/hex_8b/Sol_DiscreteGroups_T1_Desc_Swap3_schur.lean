-- Prove2me | solution 1 for DiscreteGroups.T1.Desc.Swap3.schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:44.788439+00:00
-- url     : https://prove2.me/submissions/37c1a000-0a34-42d4-a8ad-2a43329a5c48

import Mathlib
import Definitions.hex_7f.hex_e6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUniqueMatrix
import Definitions.hex_e0.hex_d2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.Desc DiscreteGroups.T1.Desc.Swap3
open DiscreteGroups.T1.Desc.TraceUniqueU3
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
namespace DiscreteGroups.T1.Desc.Swap3
theorem _root_.solution [Nontrivial Y] (S : Set (Module.End ℂ Y))
    (hirr : ∀ W : Submodule ℂ Y, (∀ g ∈ S, ∀ y ∈ W, g y ∈ W) → W = ⊥ ∨ W = ⊤)
    (z : Module.End ℂ Y) (hz : ∀ g ∈ S, Commute z g) : ∃ μ : ℂ, ∀ y, z y = μ • y := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue z
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, ?_⟩
  let W : Submodule ℂ Y := LinearMap.ker (z - μ • LinearMap.id)
  have hmem : ∀ y, y ∈ W ↔ z y = μ • y := fun y => by
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hW : ∀ g ∈ S, ∀ y ∈ W, g y ∈ W := by
    intro g hg y hy
    rw [hmem] at hy ⊢
    have h := LinearMap.congr_fun (hz g hg).eq y
    simp only [Module.End.mul_apply] at h
    rw [h, hy, map_smul]
  rcases hirr W hW with h | h
  · exact absurd ((Submodule.eq_bot_iff W).1 h v ((hmem v).2 hv.apply_eq_smul)) hv.2
  · intro y
    exact (hmem y).1 (h ▸ Submodule.mem_top)
end DiscreteGroups.T1.Desc.Swap3
