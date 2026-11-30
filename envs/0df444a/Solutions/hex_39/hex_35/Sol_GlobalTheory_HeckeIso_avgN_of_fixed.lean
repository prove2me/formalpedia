-- Prove2me | solution 1 for GlobalTheory.HeckeIso.avgN_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:29.65369+00:00
-- url     : https://prove2.me/submissions/7472ac04-5254-495e-8c5e-14e220ead4ba

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_ea.hex_41.Thm_GlobalTheory_HeckeIso_avgN_apply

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
theorem _root_.solution (ρ : G →* Module.End ℂ V) (N : Subgroup G) [Fintype (G ⧸ N)] {y : V}
    (hy : ∀ k, ρ k y = y) : avgN ρ N y = y := by
  have hc : (Fintype.card (G ⧸ N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [avgN_apply, hy, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
end GlobalTheory.HeckeIso
