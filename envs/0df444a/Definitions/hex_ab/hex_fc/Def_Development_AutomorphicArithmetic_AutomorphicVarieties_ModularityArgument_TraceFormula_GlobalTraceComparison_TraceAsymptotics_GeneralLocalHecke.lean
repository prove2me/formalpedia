-- Prove2me | Definitions.hex_ab.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_GeneralLocalHecke
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_GeneralLocalHecke
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:59:59.476985+00:00
-- url     : https://prove2.me/theorems/abfc5597-4b74-5d11-b6ea-5771bf04a59d
-- title:
--   General Local Hecke
-- statement:
--   Definitions and structural lemmas for General Local Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/GeneralLocalHecke.lean

import Definitions.hex_7a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_SplitLineAlt
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
import Definitions.hex_c2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportOutFinite
import Definitions.hex_75.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixedOpenSubgroupGLw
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
open PositivityTheory.Rg.BcB.G8
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
end Gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm


