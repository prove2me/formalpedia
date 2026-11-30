-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.unip_normSq_col
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:22:11.193251+00:00
-- url     : https://prove2.me/submissions/750164aa-ea34-4d29-9ef7-fdecf9615544

import Definitions.hex_33.hex_a9.Def_ReciprocityTheory_SemistableReduction_LatSemiSt
import Definitions.hex_d8.hex_78.Def_ReciprocityTheory_SemistableReduction_UnipotentB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (j : Fin r) :
    normSq (M *ᵥ Pi.single j 1) = ∑ i, ‖M i j‖ ^ 2 := by
  unfold normSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_single_one]
  rfl
end ReciprocityTheory.MultiplicativeHeights
