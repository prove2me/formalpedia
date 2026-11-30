-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.re_nonneg_psd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:22:06.566779+00:00
-- url     : https://prove2.me/submissions/4d14c336-e4bf-48d0-bd1f-4de65f048ea6

import Mathlib
import Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
theorem _root_.solution {H : Matrix n n ℂ} (hH : H.PosSemidef) (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ (H *ᵥ x)).re := by
  have := hH.dotProduct_mulVec_nonneg x
  exact (Complex.nonneg_iff.1 this).1
end PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
