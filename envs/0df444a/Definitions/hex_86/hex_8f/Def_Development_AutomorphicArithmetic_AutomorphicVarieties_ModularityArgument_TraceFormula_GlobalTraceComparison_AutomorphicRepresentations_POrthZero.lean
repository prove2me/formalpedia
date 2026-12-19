-- Prove2me | Definitions.hex_86.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_POrthZero
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_POrthZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:09:16.599492+00:00
-- url     : https://prove2.me/theorems/868ff81d-d320-51c9-884b-f469fc803e7a
-- title:
--   POrth Zero
-- statement:
--   Definitions and structural lemmas for POrth Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/POrthZero.lean

import Definitions.hex_7d.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_EvalBasis
import Definitions.hex_6f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_OrthZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi UpperTheory.Zero.ConvolutionTheory.EB
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.OZ
def bump (s : ℝ) : ℂ := ((max 0 (min 1 (2 - |s|)) : ℝ) : ℂ)
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.OZ


