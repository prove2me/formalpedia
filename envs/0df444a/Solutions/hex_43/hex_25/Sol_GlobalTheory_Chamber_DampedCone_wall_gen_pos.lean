-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.wall_gen_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:02:30.284984+00:00
-- url     : https://prove2.me/submissions/88c26570-23f9-4940-bf61-ab02dbc7c97b

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_34.hex_20.Thm_GlobalTheory_Chamber_DampedCone_rt_inner_wt_pos
import Theorems.hex_8f.hex_8f.Thm_GlobalTheory_Chamber_DampedCone_subset_erase
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution (h : IsPar P) (hSP : S ⊆ P) (hRS : R ⊆ S) : ∀ i, 0 < ⟪wall P S R i, gen P S R i⟫_ℝ := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · exact rt_inner_wt_pos h (mem_sdiff.1 hu).1 (subset_erase hSP hu)
  · exact (rt_inner_wt_pos (h.mono hSP) (mem_sdiff.1 hu).1 (subset_erase hRS hu)).trans_eq (real_inner_comm _ _)
end GlobalTheory.Chamber.DampedCone
