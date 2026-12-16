-- Prove2me | Definitions.hex_7e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodChartLastStepAllTuplesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodChartLastStepAllTuplesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:22:08.707474+00:00
-- url     : https://prove2.me/theorems/7e8b63b2-7d51-5f58-a48a-d531bdcbab7a
-- title:
--   Exists Good Chart Last Step All Tuples Statement
-- statement:
--   Definitions and structural lemmas for Exists Good Chart Last Step All Tuples Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGoodChartLastStepAllTuplesStatement.lean

import Mathlib
import Definitions.hex_dd.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodChartLastStepAllTuples
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


