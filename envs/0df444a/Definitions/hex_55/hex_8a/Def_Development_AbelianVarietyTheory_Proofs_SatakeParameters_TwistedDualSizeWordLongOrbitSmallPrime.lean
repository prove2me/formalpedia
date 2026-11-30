-- Prove2me | Definitions.hex_55.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordLongOrbitSmallPrime
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordLongOrbitSmallPrime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:27:41.147557+00:00
-- url     : https://prove2.me/theorems/558ade6a-0381-5e0c-8698-ba89246ad4a0
-- title:
--   Twisted Dual Size Word Long Orbit Small Prime
-- statement:
--   Definitions and structural lemmas for Twisted Dual Size Word Long Orbit Small Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualSizeWordLongOrbitSmallPrime.lean

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_3b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersLeastPowerDepthSpecStatement
import Definitions.hex_ac.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordClusterDepthLongOrbitStatement
import Definitions.hex_e0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersClusterDepthAtPrimeEqLeastPowerDepthStatement
import Definitions.hex_1c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordLetterEqPageWordStatement
import Definitions.hex_a7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSmallBoundsLeParametersRoundedSizeBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
namespace GlobalTheory.HTW.Rec
end GlobalTheory.HTW.Rec


