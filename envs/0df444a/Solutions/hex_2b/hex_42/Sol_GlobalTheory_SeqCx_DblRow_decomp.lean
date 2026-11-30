-- Prove2me | solution 1 for GlobalTheory.SeqCx.DblRow.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:53:49.996313+00:00
-- url     : https://prove2.me/submissions/5d4fef39-c6e3-4962-b0fb-f789c756e801

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_aa.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqHorizontalCycleIsBoundaryOfSlicesExact
import Theorems.hex_c4.hex_69.Thm_GlobalTheory_SeqCx_DblRow_proj_apply
import Theorems.hex_b9.hex_e6.Thm_GlobalTheory_SeqCx_DblRow_incl_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open GlobalTheory GlobalTheory.SeqCx
open GlobalTheory.SeqCx.DblRow
variable {V W : Type}
namespace GlobalTheory.SeqCx.DblRow
theorem _root_.solution (x : List V × List W →₀ ℤ) :
    x = ∑ w ∈ x.support.image Prod.snd, incl w (proj w x) := by
  ext ⟨l, w'⟩
  rw [Finsupp.finset_sum_apply]
  simp only [incl_apply, proj_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · symm
    by_contra hne
    exact h (Finset.mem_image.2 ⟨(l, w'), Finsupp.mem_support_iff.2 (Ne.symm hne), rfl⟩)
end GlobalTheory.SeqCx.DblRow
