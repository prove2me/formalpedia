-- Prove2me | Definitions.hex_35.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeStandardTwistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeStandardTwistStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:58:26.197939+00:00
-- url     : https://prove2.me/theorems/35805be2-3b37-59bd-a7f5-63c53d8c2ea7
-- title:
--   Hecke Standard Twist Statement
-- statement:
--   Definitions and structural lemmas for Hecke Standard Twist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeStandardTwistStatement.lean

import Mathlib
import Definitions.hex_bb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeStandardTwist
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


