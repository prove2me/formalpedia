-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.lgA_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:35:10.934875+00:00
-- url     : https://prove2.me/submissions/8d2139b3-43a2-4560-a4bf-81a72d02b453

import Definitions.hex_3b.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExponentMatrixFirstDepthEq
import Definitions.hex_02.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMHypOf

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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (p a r : ℕ) (hp : 1 < p) (hr : 1 ≤ r) : 1 ≤ lgA p a r := by
  unfold lgA
  have : 0 ≤ Real.logb p (8 * a + r) := by
    apply Real.logb_nonneg (by exact_mod_cast hp)
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    linarith
  linarith
end Formalism.MainNotions.G.SymmetricFormBlocks
