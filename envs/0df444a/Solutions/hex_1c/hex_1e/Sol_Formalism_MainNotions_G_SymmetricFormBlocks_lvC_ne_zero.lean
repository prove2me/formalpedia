-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.lvC_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:35:21.481031+00:00
-- url     : https://prove2.me/submissions/d7ef43c6-0b8d-4e2c-a02c-a754a0e7a0f4

import Definitions.hex_fc.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodCountMem
import Definitions.hex_e3.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegFactNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM Formalism.GM.M Formalism.GM.ProjS
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (j : Fin G.T.t → ℕ) (jp : ℕ) : lvC (r := r) G j jp ≠ 0 := by
  unfold lvC
  refine mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _))) (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero ?_
      (Nat.factorial_ne_zero _)) (mul_ne_zero ?_ (Nat.factorial_ne_zero _)))
  · exact (Nat.choose_pos (by omega)).ne'
  · exact (Nat.choose_pos (by omega)).ne'
end Formalism.MainNotions.G.SymmetricFormBlocks
