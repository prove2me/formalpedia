-- Prove2me | Definitions.hex_bf.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_UnramOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_UnramOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:07:03.755714+00:00
-- url     : https://prove2.me/theorems/bfdef2b0-7e93-5abe-b2b6-3ee0cdc8479a
-- title:
--   Unram Of
-- statement:
--   Definitions and structural lemmas for Unram Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/UnramOf.lean

import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_0d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointEqOfSectionComponentsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open scoped Classical


