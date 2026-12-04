-- Prove2me | Definitions.hex_b5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepDatumCompletionEqColumnTestFunction
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepDatumCompletionEqColumnTestFunction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:28:51.184108+00:00
-- url     : https://prove2.me/theorems/b51fd316-dfc5-56c0-9544-f5943a8d2183
-- title:
--   Step Datum Completion Eq Column Test Function
-- statement:
--   Definitions and structural lemmas for Step Datum Completion Eq Column Test Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StepDatumCompletionEqColumnTestFunction.lean

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_87.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastStepTestFunctionsAgreeRationalPointsStatement
import Definitions.hex_49.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TypeChainPrincipalEntryNeZero
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.LastStepProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.SymBridge.LastStepProof


