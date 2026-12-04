-- Prove2me | Definitions.hex_f8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointInFamilyCrystallineStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointInFamilyCrystallineStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:12:54.159976+00:00
-- url     : https://prove2.me/theorems/f8dadc2d-339d-5a2e-b68e-97a5f5ec62a1
-- title:
--   Point In Family Crystalline Statement
-- statement:
--   Definitions and structural lemmas for Point In Family Crystalline Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointInFamilyCrystallineStatement.lean

import Mathlib
import Definitions.hex_0d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointInFamilyCrystalline
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal


