-- Prove2me | solution 1 for GlobalTheory.ChamberFlip.lowTop_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:13:46.573547+00:00
-- url     : https://prove2.me/submissions/02ac959f-af30-4966-acd9-d5c54af38ab7

import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolic
import Theorems.hex_7b.hex_b1.Thm_GlobalTheory_ChamberFlip_below_trans
import Theorems.hex_57.hex_58.Thm_GlobalTheory_ChamberFlip_zero_below

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.ChamberFlip
open Finset GlobalTheory.Chamber
variable {k : ℕ}
namespace GlobalTheory.ChamberFlip
theorem _root_.solution {S : Finset (SV k)} (hS : ∀ x ∈ S, ∀ y ∈ S, Below x y ∨ Below y x) :
    lowTop S ∈ insert 0 S ∧ ∀ b ∈ S, Below b (lowTop S) := by
  have h : ∃ a ∈ insert 0 S, ∀ b ∈ insert 0 S, Below b a :=
    exists_top (r := Below) (fun a b c h h' => below_trans h h') _ (insert_nonempty _ _) fun x hx y hy => by
      rcases mem_insert.1 hx with rfl | hx
      · exact .inl (zero_below _)
      rcases mem_insert.1 hy with rfl | hy
      · exact .inr (zero_below _)
      exact hS x hx y hy
  rw [lowTop, dif_pos h]
  exact ⟨h.choose_spec.1, fun b hb => h.choose_spec.2 b (mem_insert_of_mem hb)⟩
end GlobalTheory.ChamberFlip
