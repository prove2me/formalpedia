-- Prove2me | Definitions.hex_56.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_LocalFieldTopologyFacts
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_LocalFieldTopologyFacts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:14:38.702693+00:00
-- url     : https://prove2.me/theorems/566fb865-87a4-5edb-b770-dd652f25bac8
-- title:
--   Local Field Topology Facts
-- statement:
--   Definitions and structural lemmas for Local Field Topology Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/OrbitalCosetFiniteness/LocalFieldTopologyFacts.lean

import Definitions.hex_99.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_CvGelfandAlt
import Definitions.hex_10.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_CvHecke
import Definitions.hex_98.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_HintTranslate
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
open PositivityTheory.Rg.BcB.G8 UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
open scoped Classical
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Th
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Th


