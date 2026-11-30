-- Prove2me | solution 1 for PositivityTheory.jumpWindows.PositiveMatrixBlocks.mul_posM_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:58:50.34985+00:00
-- url     : https://prove2.me/submissions/d3b80636-c7ae-448c-b54c-bad109d74e92

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_f0.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_PositiveMatrixBlocks
import Theorems.hex_b3.hex_b6.Thm_PositivityTheory_jumpWindows_PositiveMatrixBlocks_posM_col
import Theorems.hex_c2.hex_0c.Thm_PositivityTheory_jumpWindows_PositiveMatrixBlocks_mul_posM_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.PositiveMatrixBlocks
variable {R : Type} [CommRing R] {a : ℕ}
namespace PositivityTheory.jumpWindows.PositiveMatrixBlocks
theorem _root_.solution (m : ℕ) (y : UnipotentBlockColumnIndex a m m → R) (h : GL (Fin a) R) (hB : GlobalTheory m h) :
    h.val * posM (Subtype.val : UnipotentBlockColumnIndex a m m → Fin a × Fin a) y =
      posM Subtype.val (fun t : UnipotentBlockColumnIndex a m m => ∑ s, h.val t.1.1 s.1.1 * y s) := by
  ext i k
  rw [mul_posM_apply, posM_col]
  split_ifs with hc
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_pos (Fin.ext (by have := s.2; omega))]
  · refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hs
    · have h2 := s.2
      have hk : (k : ℕ) = m := by rw [← hs]; omega
      have hi : m ≤ (i : ℕ) := by
        by_contra hh
        exact hc ⟨by omega, hk⟩
      rw [hB i s.1.1 (Or.inl hi), Matrix.one_apply_ne, zero_mul]
      intro e
      rw [← e] at h2
      omega
    · rfl
end PositivityTheory.jumpWindows.PositiveMatrixBlocks
