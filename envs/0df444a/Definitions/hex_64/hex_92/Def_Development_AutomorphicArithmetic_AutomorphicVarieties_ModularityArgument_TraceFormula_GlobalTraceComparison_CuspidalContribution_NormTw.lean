-- Prove2me | Definitions.hex_64.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_NormTw
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_NormTw
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:21:14.993253+00:00
-- url     : https://prove2.me/theorems/64922679-5c37-5b4f-b8c3-766300372c90
-- title:
--   Norm Tw
-- statement:
--   Definitions and structural lemmas for Norm Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/NormTw.lean

import Definitions.hex_32.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_LevShrink
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_CuspSupportOf
import Definitions.hex_7a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieCentralElementTraceStatement
import Definitions.hex_df.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceOperatorEigenvalueSumStatement
import Definitions.hex_62.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralEigenExponentialStatement
import Definitions.hex_7c.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AuxiliaryCuspLemmaStatement
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTwistBound
import Definitions.hex_87.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacter
import Definitions.hex_a7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTwA
import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStringStepB
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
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
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp
open GlobalTheory.Mem.Chr.CharModel
open scoped nonZeroDivisors
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E]
end SlopeTestRemainingChoices
section Aux2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end Aux2
section Aux3
open UpperTheory.V.Cj.S (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
end Aux3
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp


