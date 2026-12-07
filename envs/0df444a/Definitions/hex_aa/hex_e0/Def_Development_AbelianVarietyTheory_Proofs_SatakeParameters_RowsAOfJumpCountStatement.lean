-- Prove2me | Definitions.hex_aa.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsAOfJumpCountStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsAOfJumpCountStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:03.957435+00:00
-- url     : https://prove2.me/theorems/aae05b6d-6f92-5763-b243-8b86ed15eb1a
-- title:
--   Rows AOf Jump Count Statement
-- statement:
--   Definitions and structural lemmas for Rows AOf Jump Count Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowsAOfJumpCountStatement.lean

import Mathlib
import Definitions.hex_16.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsAOfJumpCount
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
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


