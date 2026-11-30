-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.KAKB.cayley_inverse_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T11:46:24.944636+00:00
-- url     : https://prove2.me/submissions/9e4ecb9e-695c-4d9c-ad79-e5fec466b176

import Mathlib
import Definitions.hex_44.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_IsSingTest
import Definitions.hex_e3.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CayleyMulConjTranspose
import Theorems.hex_54.hex_e7.Thm_PositivityTheory_Rg_Sw_KAKB_cayley_conjTranspose_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.KAKB
open PositivityTheory.Rg.Sw
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.KAKB
theorem _root_.solution : C1 n * C0 n = 1 := by
  rw [C1, Matrix.smul_mul, cayley_conjTranspose_mul, smul_smul]; norm_num
end PositivityTheory.Rg.Sw.KAKB
