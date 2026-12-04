-- Prove2me | Definitions.hex_9f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalPointThetaExhaustionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalPointThetaExhaustionStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T04:14:10.736579+00:00
-- url     : https://prove2.me/theorems/9f1cc6ac-bbaf-5a01-86e1-2836467d5a19
-- title:
--   Local Point Theta Exhaustion Statement
-- statement:
--   Definitions and structural lemmas for Local Point Theta Exhaustion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalPointThetaExhaustionStatement.lean

import Mathlib
import Definitions.hex_4f.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalPointThetaExhaustion
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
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


