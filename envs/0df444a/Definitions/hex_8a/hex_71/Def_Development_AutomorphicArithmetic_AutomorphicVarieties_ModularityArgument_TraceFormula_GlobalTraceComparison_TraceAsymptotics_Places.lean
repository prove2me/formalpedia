-- Prove2me | Definitions.hex_8a.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_Places
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_Places
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:58:38.947282+00:00
-- url     : https://prove2.me/theorems/8a7126d9-102c-5d97-a4a4-fe71ee8efc26
-- title:
--   Places
-- statement:
--   Definitions and structural lemmas for Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/Places.lean

import Definitions.hex_7a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_SplitLineAlt
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitAtIffCPlNeAndCPlCPl
import Definitions.hex_11.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDegreeOneAvoiding
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimePlacesSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB.G8
open UpperTheory.V.Af.Bc (cPl)
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm


