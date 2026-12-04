-- Prove2me | Definitions.hex_d3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRealSubfieldPlaceInRamifiedSetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRealSubfieldPlaceInRamifiedSetStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:46:39.148215+00:00
-- url     : https://prove2.me/theorems/d3328f82-e0e0-599f-b0d9-9305403f4ac1
-- title:
--   Exists Real Subfield Place In Ramified Set Statement
-- statement:
--   Definitions and structural lemmas for Exists Real Subfield Place In Ramified Set Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRealSubfieldPlaceInRamifiedSetStatement.lean

import Mathlib
import Definitions.hex_ba.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRealSubfieldPlaceInRamifiedSet
import Mathlib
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


