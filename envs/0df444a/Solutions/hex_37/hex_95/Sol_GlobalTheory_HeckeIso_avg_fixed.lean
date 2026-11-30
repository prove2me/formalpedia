-- Prove2me | solution 1 for GlobalTheory.HeckeIso.avg_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:16:12.144564+00:00
-- url     : https://prove2.me/submissions/673ee6fb-aadd-4535-be82-fd1f0c41d450

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_HeckeIso_rho_mul
import Theorems.hex_72.hex_72.Thm_GlobalTheory_HeckeIso_avg_mem_locAlg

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
theorem _root_.solution {A B : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hJ : ∀ k ∈ J, ∃ x ∈ A ⊓ J, ∃ y ∈ B ⊓ J, k = x * y) {P : Module.End ℂ V} (hP : IsAvg ρ (A ⊓ J) P) {s : V}
    (hs : ∀ y ∈ B ⊓ J, ρ y s = s) : ∀ k ∈ J, ρ k (P s) = P s := by
  intro k hk
  obtain ⟨x, hx, y, hy, rfl⟩ := hJ k hk
  rw [rho_mul, ← (avg_mem_locAlg hc inf_le_left hP).1 y hy.1, hs y hy, hP.fix _ x hx]
end GlobalTheory.HeckeIso
