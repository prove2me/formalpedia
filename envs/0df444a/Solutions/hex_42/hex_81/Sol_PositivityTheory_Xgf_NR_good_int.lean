-- Prove2me | solution 1 for PositivityTheory.Xgf.NR.good_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:54:25.438812+00:00
-- url     : https://prove2.me/submissions/cd6ac193-2d7e-40f1-8062-29c18e94f6ef

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9b.hex_02.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RatProductFormula
import Theorems.hex_4c.hex_bd.Thm_PositivityTheory_Xgf_NR_good_neg
import Theorems.hex_db.hex_ee.Thm_PositivityTheory_Xgf_NR_good_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.NR
namespace PositivityTheory.Xgf.NR
theorem _root_.solution (z : ℤ) (hz : z ≠ 0) : Good z := by
  rcases Int.natAbs_eq z with h | h
  · rw [h, Int.cast_natCast]; exact good_nat _ (Int.natAbs_ne_zero.2 hz)
  · rw [h, Int.cast_neg, Int.cast_natCast]; exact good_neg (good_nat _ (Int.natAbs_ne_zero.2 hz))
end PositivityTheory.Xgf.NR
