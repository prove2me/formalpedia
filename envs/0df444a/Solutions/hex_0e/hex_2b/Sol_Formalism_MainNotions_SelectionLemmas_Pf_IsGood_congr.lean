-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.IsGood_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:46:39.916552+00:00
-- url     : https://prove2.me/submissions/4daddf08-1d12-4b02-8bbd-0e71b4853064

import Definitions.hex_9a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumSingleApplyZero
import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_a1.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TauDegreeOnPathBound
import Theorems.hex_bb.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_mem
import Theorems.hex_4b.hex_19.Thm_Formalism_MainNotions_SelectionLemmas_Pf_oldest_letter_in_segment


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ) [NeZero K]
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (j : ℤ) {b b' : ℤ → ℕ} (h : ∀ x, x < X.F.fr j 0 → b x = b' x)
    {μ : Fin (segN X.F j + 1) → Fin (r + K) → ℤ} (hG : X.IsGood p K j b μ) : X.IsGood p K j b' μ := by
  classical
  intro i hi
  have hlate : segE X.F j i ∈ X.toLate j := Finset.mem_filter.mpr ⟨segE_mem X.F j i, hi⟩
  have hold := (oldest_letter_in_segment p n' r K X hX j _ hlate).2
  have hth : X.thc p K j b' (segE X.F j i) = X.thc p K j b (segE X.F j i) := by
    unfold Dat.thc
    split_ifs with hW
    · rfl
    · have hLL := hold hW
      unfold Frames.LLset at hLL
      have hlt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hLL).1).2
      rw [h _ hlt]
  rw [hth]
  exact hG i hi
end Formalism.MainNotions.SelectionLemmas.Pf
