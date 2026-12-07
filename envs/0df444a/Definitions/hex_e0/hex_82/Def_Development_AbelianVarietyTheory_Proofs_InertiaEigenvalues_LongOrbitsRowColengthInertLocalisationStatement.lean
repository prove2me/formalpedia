-- Prove2me | Definitions.hex_e0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LongOrbitsRowColengthInertLocalisationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LongOrbitsRowColengthInertLocalisationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:41:12.96938+00:00
-- url     : https://prove2.me/theorems/e082fbd3-aed3-505b-b4ee-1882d53e7f86
-- title:
--   Long Orbits Row Colength Inert Localisation Statement
-- statement:
--   Definitions and structural lemmas for Long Orbits Row Colength Inert Localisation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LongOrbitsRowColengthInertLocalisationStatement.lean

import Mathlib
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LongOrbitsRowColengthInertLocalisation
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink


