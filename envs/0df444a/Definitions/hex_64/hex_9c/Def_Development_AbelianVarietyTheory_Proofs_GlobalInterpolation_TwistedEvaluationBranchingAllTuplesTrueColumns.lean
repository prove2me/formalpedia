-- Prove2me | Definitions.hex_64.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedEvaluationBranchingAllTuplesTrueColumns
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedEvaluationBranchingAllTuplesTrueColumns
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:24:24.533843+00:00
-- url     : https://prove2.me/theorems/649cd712-10e9-58d3-be73-0eac1506c5e0
-- title:
--   Twisted Evaluation Branching All Tuples True Columns
-- statement:
--   Definitions and structural lemmas for Twisted Evaluation Branching All Tuples True Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedEvaluationBranchingAllTuplesTrueColumns.lean

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_a5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToFormsStatement
import Definitions.hex_ed.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralCoordinatesTwistedTrueChainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


