-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.yd_colLen_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:01:08.416912+00:00
-- url     : https://prove2.me/submissions/f4e737a9-1b14-45a2-b59a-38145901e5f1

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds
namespace Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
theorem _root_.solution (μ : YoungDiagram) (c : ℕ) : μ.colLen c ≤ μ.colLen 0 := μ.colLen_anti 0 c (Nat.zero_le c)
end Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
