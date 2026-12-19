-- Prove2me | Definitions.hex_27.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_SplitLim
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_SplitLim
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:11:21.852897+00:00
-- url     : https://prove2.me/theorems/2724c072-2d46-546b-861b-a235ef36ef39
-- title:
--   Split Lim
-- statement:
--   Definitions and structural lemmas for Split Lim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/SplitLim.lean

import Definitions.hex_32.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_LevShrink
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_CuspSupportOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.LFun UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp


