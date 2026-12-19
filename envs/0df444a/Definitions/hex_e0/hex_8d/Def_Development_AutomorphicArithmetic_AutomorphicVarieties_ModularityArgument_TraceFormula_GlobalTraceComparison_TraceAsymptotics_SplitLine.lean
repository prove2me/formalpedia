-- Prove2me | Definitions.hex_e0.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_SplitLine
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_SplitLine
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:57:06.873693+00:00
-- url     : https://prove2.me/theorems/e08d3ab9-f7ec-5797-85fa-b780f0ac4cc9
-- title:
--   Split Line
-- statement:
--   Definitions and structural lemmas for Split Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/SplitLine.lean

import Definitions.hex_7a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_SplitLineAlt
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.LFun.SatCompare
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace G] [IsTopologicalGroup G]
end
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm


