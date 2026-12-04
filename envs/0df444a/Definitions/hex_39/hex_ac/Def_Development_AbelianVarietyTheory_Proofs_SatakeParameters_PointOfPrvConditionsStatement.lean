-- Prove2me | Definitions.hex_39.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointOfPrvConditionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointOfPrvConditionsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T06:34:57.284225+00:00
-- url     : https://prove2.me/theorems/39acfc80-ceaa-5bf4-8ee4-f65d524cbded
-- title:
--   Point Of Prv Conditions Statement
-- statement:
--   Definitions and structural lemmas for Point Of Prv Conditions Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointOfPrvConditionsStatement.lean

import Mathlib
import Definitions.hex_fb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointOfConditions
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


