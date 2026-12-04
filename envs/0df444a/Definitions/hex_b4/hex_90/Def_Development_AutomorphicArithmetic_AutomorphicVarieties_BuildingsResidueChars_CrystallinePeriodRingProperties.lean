-- Prove2me | Definitions.hex_b4.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CrystallinePeriodRingProperties
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CrystallinePeriodRingProperties
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:52.365912+00:00
-- url     : https://prove2.me/theorems/b4903f29-bbbd-580f-9a9e-2843a79add46
-- title:
--   Crystalline Period Ring Properties
-- statement:
--   Definitions and structural lemmas for Crystalline Period Ring Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CrystallinePeriodRingProperties.lean

import Definitions.hex_a2.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_WdDefs
import Definitions.hex_79.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCharacterRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp


