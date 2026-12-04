-- Prove2me | Definitions.hex_51.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordConditionsAtPlaceOfFrobeniusOrbit
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordConditionsAtPlaceOfFrobeniusOrbit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:15:20.583805+00:00
-- url     : https://prove2.me/theorems/5120a0c9-7963-5b8a-b086-ffff03d9766c
-- title:
--   Word Conditions At Place Of Frobenius Orbit
-- statement:
--   Definitions and structural lemmas for Word Conditions At Place Of Frobenius Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WordConditionsAtPlaceOfFrobeniusOrbit.lean

import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingMapsIntoGoodExtension
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsOfConjugatesMem
import Definitions.hex_28.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalFieldDegreeEqRamificationMulInertiaStatement
import Definitions.hex_49.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceCompletionLeMaxUnramifiedAway2qdStatement
import Definitions.hex_3e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeInSumTwistedDualsFitsWordStatement
import Definitions.hex_73.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTwistedDualFitsWordFewSmallJumpsStatement
import Definitions.hex_9f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordParametersNumbersStatement
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WachFunctorLettersInverseFrobeniusOrbitStatement
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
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


