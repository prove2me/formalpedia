-- Prove2me | Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralTwistPrimeEqDeepFiniteSum
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralTwistPrimeEqDeepFiniteSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T17:58:30.888975+00:00
-- url     : https://prove2.me/theorems/bff8aa59-b1c5-53ca-b902-0d9a313d43ab
-- title:
--   Unfolding Integral Twist Prime Eq Deep Finite Sum
-- statement:
--   Definitions and structural lemmas for Unfolding Integral Twist Prime Eq Deep Finite Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralTwistPrimeEqDeepFiniteSum.lean

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsGLExistsUnique
import Definitions.hex_0e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionsAgreeRationalPointsStatement
import Definitions.hex_8e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistSupportPeriodicLevels
import Definitions.hex_4c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralPositionOneEqFiniteSumStatement
import Definitions.hex_43.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearWeilActionSupportAndPeriodIntegralStatement
import Definitions.hex_32.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionMatrixBoundedRationalAutIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
namespace GlobalTheory.TwSumAgree
end GlobalTheory.TwSumAgree


