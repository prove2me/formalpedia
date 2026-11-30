-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.dc_dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:22:11.594888+00:00
-- url     : https://prove2.me/submissions/27d8f776-af06-4dd2-b03e-8fbce3fbbb1c

import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
import Definitions.hex_4b.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanCup
import Theorems.hex_72.hex_6f.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_dc_cons
import Theorems.hex_f2.hex_a2.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_dc_sub
import Theorems.hex_fb.hex_34.Thm_UpperTheory_Reformulated_B_Qj27_dc_cons


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {Y : Type}
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
theorem _root_.solution : ∀ (m : ℕ) (F : (Fin (m + 1) → Y) → ℝ), dc (dc F) = 0
  | 0, F => by
    funext y
    simp [dc, Fin.sum_univ_succ]
    have hCD : (fun j : Fin 1 => y (Fin.succAbove 1 (Fin.succAbove 1 j))) =
        fun j => y (Fin.succAbove 2 (Fin.succAbove 1 j)) := by
      funext j; fin_cases j; rfl
    rw [hCD]
    ring
  | m + 1, F => by
    funext y
    rw [← Fin.cons_self_tail y, dc_cons]
    have e : (fun w' => dc F (Fin.cons (y 0) w')) = F - dc (fun w' => F (Fin.cons (y 0) w')) := by
      funext w'; rw [dc_cons]; rfl
    rw [e, dc_sub, solution m]
    simp
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
