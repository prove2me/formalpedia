-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.twist_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:49.348337+00:00
-- url     : https://prove2.me/submissions/447f58af-a835-4bb1-9ca0-eb8c9ce9b132

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
import Theorems.hex_c6.hex_4d.Thm_LateralTheory_E_TorSecPf_eps_mul_sum
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] {ε : ZMod q → A}
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (hε : CompleteOrthogonalIdempotents ε) (z : ZMod q → A)
    (h : ∀ k, ∑ c, ε c * z (k + c) = 0) (m : ZMod q) : z m = 0 := by
  have hd : ∀ d, ε d * z m = 0 := by
    intro d
    have := congrArg (ε d * ·) (h (m - d))
    simp only [mul_zero] at this
    rw [eps_mul_sum hε d, sub_add_cancel] at this
    exact this
  rw [← one_mul (z m), ← hε.complete, Finset.sum_mul]
  exact Finset.sum_eq_zero fun d _ => hd d
end LateralTheory.E.TorSecPf
