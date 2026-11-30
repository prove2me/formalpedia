-- Prove2me | solution 1 for GlobalTheory.HeckeIso.locAlg_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:08:03.331823+00:00
-- url     : https://prove2.me/submissions/64ac5379-0bcb-4c4a-95cd-c81f3f24847c

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph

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
variable {ρ : G →* Module.End ℂ V}
variable {ι : Type} (ρ : G →* Module.End ℂ V) (Gv Gc : ι → Subgroup G) (J : Subgroup G)
variable {ρ Gv Gc J}
namespace GlobalTheory.HeckeIso
theorem _root_.solution {A B A' B' : Subgroup G} (hle : A' ≤ B) {d d' : Module.End ℂ V} (hd : d ∈ locAlg ρ A B)
    (hd' : d' ∈ locAlg ρ A' B') (x : V) : d (d' x) = d' (d x) := by
  have := hd'.2 (LinearMap.graph d) (fun y hy z hz => by
    rw [LinearMap.mem_graph_iff] at hz ⊢
    simp only [hz, hd.1 y (hle hy)]) (x, d x) (by simp)
  rw [LinearMap.mem_graph_iff] at this
  exact this.symm
end GlobalTheory.HeckeIso
