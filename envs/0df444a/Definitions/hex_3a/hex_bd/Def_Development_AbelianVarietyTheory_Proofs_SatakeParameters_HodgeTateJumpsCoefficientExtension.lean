-- Prove2me | Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgeTateJumpsCoefficientExtension
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgeTateJumpsCoefficientExtension
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:35:43.10379+00:00
-- url     : https://prove2.me/theorems/3abd5d11-f047-58a2-8b67-909ae3ece9e9
-- title:
--   Hodge Tate Jumps Coefficient Extension
-- statement:
--   Definitions and structural lemmas for Hodge Tate Jumps Coefficient Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgeTateJumpsCoefficientExtension.lean

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HodgeTateJumpsAtModulesForSign
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ca.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpsOfCrystallineTwistBlockDecompositionStatement
import Definitions.hex_ef.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBaseReads
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalJumpSetsEqIntegerMultisetsTwistedDualStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
namespace GlobalTheory.HTW.Rec
end GlobalTheory.HTW.Rec


