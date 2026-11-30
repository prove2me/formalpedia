-- Prove2me | solution 1 for GlobalTheory.HeckeIso.exists_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:29:28.004809+00:00
-- url     : https://prove2.me/submissions/1d2733ce-af24-44d4-82e7-d4fdb4804676

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_1d.hex_ef.Thm_GlobalTheory_HeckeIso_exists_avg_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.HeckeIso
theorem _root_.solution (ρ : G →* Module.End ℂ V) (K : Subgroup G)
    (hfin : ∀ x, ((fun k => ρ k x) '' (K : Set G)).Finite) : ∃ P, IsAvg ρ K P := by
  obtain ⟨P, h1, h2, h3, h4⟩ := exists_avg_top (ρ.comp K.subtype) (fun x => (hfin x).subset (by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, k.2, rfl⟩))
  refine ⟨P, fun x k hk => h1 x ⟨k, hk⟩, fun x hx => h2 x fun k => hx k k.2, fun x k hk => h3 x ⟨k, hk⟩,
    fun x y => ?_⟩
  obtain ⟨ι, i, k, c, e1, e2⟩ := h4 x y
  exact ⟨ι, i, fun j => k j, c, fun j => (k j).2, e1, e2⟩
end GlobalTheory.HeckeIso
