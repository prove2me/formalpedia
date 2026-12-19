-- Prove2me | Definitions.hex_2c.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PSatAll
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PSatAll
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:15:31.692244+00:00
-- url     : https://prove2.me/theorems/2cc09cce-6159-5787-ac4f-5e74817f2be1
-- title:
--   PSat All
-- statement:
--   Definitions and structural lemmas for PSat All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PSatAll.lean

import Definitions.hex_83.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_SlotBasic
import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_95.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFlipGL
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG GlobalTheory.BCT GlobalTheory.LFun
open UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi UpperTheory.Zero.ConvolutionTheory.EB
noncomputable section
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
end


