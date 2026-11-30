-- Prove2me | solution 1 for GlobalTheory.HeckeIso.avgN_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:28.478163+00:00
-- url     : https://prove2.me/submissions/b94a9bde-3eac-41ed-b7f8-251b8e1a5e7b

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_ea.hex_41.Thm_GlobalTheory_HeckeIso_avgN_apply
import Theorems.hex_71.hex_fb.Thm_GlobalTheory_HeckeIso_out_apply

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
theorem _root_.solution (ρ : G →* Module.End ℂ V) (N : Subgroup G) [Fintype (G ⧸ N)] {x : V}
    (hx : ∀ s ∈ N, ρ s x = x) (k : G) : ρ k (avgN ρ N x) = avgN ρ N x := by
  have key : ∀ q : G ⧸ N, ρ k (ρ q.out x) = ρ ((k • q).out) x := by
    intro q
    have e0 : k • q = ((k * q.out : G) : G ⧸ N) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [e0, out_apply ρ N hx, map_mul, Module.End.mul_apply]
  simp only [avgN_apply, map_smul, map_sum, key]
  congr 1
  exact Equiv.sum_comp (MulAction.toPerm k) (fun q : G ⧸ N => ρ q.out x)
end GlobalTheory.HeckeIso
