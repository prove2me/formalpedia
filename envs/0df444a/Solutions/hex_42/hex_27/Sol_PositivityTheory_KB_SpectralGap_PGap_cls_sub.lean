-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.cls_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:58.686862+00:00
-- url     : https://prove2.me/submissions/85efc678-be8d-40a7-9228-74d65f0c186d

import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Theorems.hex_69.hex_50.Thm_PositivityTheory_KB_SpectralGap_PGap_good_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap
variable {Λ S : Type} [Group Λ] [Group S] [MeasurableSpace S] (j : Λ →* S) (B : Subgroup Λ)
  (μ : Measure S) (DB : Set S)
variable {j B μ DB}
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {u v : S → ℝ} (hu : Good j B μ DB u) (hv : Good j B μ DB v) :
    cls j B μ DB (fun x => u x - v x) = cls j B μ DB u - cls j B μ DB v := by
  unfold cls
  rw [dif_pos (good_sub hu hv), dif_pos hu, dif_pos hv]
  exact MemLp.toLp_sub (memLp_lift hu) (memLp_lift hv)
end PositivityTheory.KB.SpectralGap.PGap
