-- Prove2me | Definitions.hex_6f.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_ThetaInvolutionFacts
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_ThetaInvolutionFacts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:10:48.312488+00:00
-- url     : https://prove2.me/theorems/6f126d1c-7785-570d-b4b1-53e1da9945f4
-- title:
--   Theta Involution Facts
-- statement:
--   Definitions and structural lemmas for Theta Involution Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/OrbitalCosetFiniteness/ThetaInvolutionFacts.lean

import Definitions.hex_99.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_CvGelfandAlt
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFinitenessStatement
import Definitions.hex_aa.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralPropertiesStatement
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
open scoped Classical Pointwise
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Th
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Th


