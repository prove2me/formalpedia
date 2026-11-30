-- Prove2me | Definitions.hex_66.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ArchimedeanRestrictionStronglyContinuous
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ArchimedeanRestrictionStronglyContinuous
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:52:53.677912+00:00
-- url     : https://prove2.me/theorems/6656fa17-760b-5037-b436-9767494cc393
-- title:
--   Archimedean Restriction Strongly Continuous
-- statement:
--   Definitions and structural lemmas for Archimedean Restriction Strongly Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ArchimedeanRestrictionStronglyContinuous.lean

import Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
import Definitions.hex_5a.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrcTendstoVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def RepInf (X : CData) : Prop := ∀ F : X.L2, Continuous fun g : X.I.Ginf => X.R (g, 1) F
end Formalism.MainNotions.LeviCoordinates
end


