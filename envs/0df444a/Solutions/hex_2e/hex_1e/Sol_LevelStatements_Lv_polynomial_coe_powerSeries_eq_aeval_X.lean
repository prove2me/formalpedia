-- Prove2me | solution 1 for LevelStatements.Lv.polynomial_coe_powerSeries_eq_aeval_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:05:53.282318+00:00
-- url     : https://prove2.me/submissions/86348df9-c84c-4b09-8852-dd350d13d25e

import Definitions.hex_95.hex_23.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCycloStatement
import Definitions.hex_82.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PolynomialCoePowerSeriesEqAevalX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries
namespace LevelStatements.Lv
theorem _root_.solution {O : Type*} [CommRing O] (P : Polynomial O) :
    (P : PowerSeries O) = Polynomial.aeval (X : PowerSeries O) P := by
  rw [Polynomial.aeval_def]
  exact Polynomial.eval₂_C_X_eq_coe.symm
end LevelStatements.Lv
