-- Prove2me | solution 1 for LateralTheory.DivDb.ScalarFixedPointsUnderAeval.comm_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:53:49.534901+00:00
-- url     : https://prove2.me/submissions/92167f11-77d6-41ba-98d3-7384c7678c3e

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalEig
import Definitions.hex_7f.hex_7e.Def_Development_EtaleCohomology_DivisorCycles_FixScalOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ScalarFixedPointsUnderAeval
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
namespace LateralTheory.DivDb.ScalarFixedPointsUnderAeval
theorem _root_.solution (y p : Mat C N) (h : Commute y p) (Q : C[X]) : Commute (aeval y Q) p := by
  induction Q using Polynomial.induction_on with
  | C a => simpa using Algebra.commute_algebraMap_left a p
  | add f g hf hg => simpa using hf.add_left hg
  | monomial k a _ =>
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    exact (Algebra.commute_algebraMap_left a p).mul_left (h.pow_left _)
end LateralTheory.DivDb.ScalarFixedPointsUnderAeval
