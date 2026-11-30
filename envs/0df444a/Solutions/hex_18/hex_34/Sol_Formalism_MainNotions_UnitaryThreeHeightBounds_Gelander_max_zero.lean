-- Prove2me | solution 1 for Formalism.MainNotions.UnitaryThreeHeightBounds.Gelander.max_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:54:59.655301+00:00
-- url     : https://prove2.me/submissions/aa9f9a66-ab7f-4944-ab42-768185cee1f6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas
import Definitions.hex_4f.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedPowerSeriesLemmas
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV
open Formalism Formalism.MainNotions Formalism.MainNotions.UnitaryThreeHeightBounds
variable (D : D7) (V : VData D)
variable {D}
variable (D)
open NumberField IsDedekindDomain
variable {D}
variable {V}
variable (D V)
namespace Formalism.MainNotions.UnitaryThreeHeightBounds
namespace Gelander
theorem _root_.solution {X : SymSp} {β : ℝ} (h : Gelander X β) : Gelander X (max β 0) := by
  intro K _ h2 hc M hM h3
  exact (h K h2 hc M hM h3).trans (mul_le_mul_of_nonneg_right (le_max_left β 0) (X.vol_nonneg K M))
end Gelander
end Formalism.MainNotions.UnitaryThreeHeightBounds
