-- Prove2me | Definitions.hex_2d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamJointBCD
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamJointBCD
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:22:58.317294+00:00
-- url     : https://prove2.me/theorems/2d225a93-6b3b-5a76-91dc-9ecefe6fa42e
-- title:
--   Fam Joint BCD
-- statement:
--   Definitions and structural lemmas for Fam Joint BCD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FamJointBCD.lean

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HodgeTateJumpsAtModulesForSign
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_84.hex_ee.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_ClusteredLetterwiseBoxes
import Definitions.hex_3a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertLongOrbitWordConditionsOfLargeScale
import Definitions.hex_55.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeWordConditionsOfLargeScale
import Definitions.hex_4f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamJEpsPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
namespace GlobalTheory
end GlobalTheory


