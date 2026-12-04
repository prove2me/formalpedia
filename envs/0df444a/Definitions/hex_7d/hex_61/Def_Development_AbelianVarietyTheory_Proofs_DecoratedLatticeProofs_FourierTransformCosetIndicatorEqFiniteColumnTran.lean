-- Prove2me | Definitions.hex_7d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierTransformCosetIndicatorEqFiniteColumnTran
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierTransformCosetIndicatorEqFiniteColumnTran
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:28:45.605715+00:00
-- url     : https://prove2.me/theorems/7d617db1-ce7a-5ce4-8c3c-1c1231b915af
-- title:
--   Fourier Transform Coset Indicator Eq Finite Column Tran
-- statement:
--   Definitions and structural lemmas for Fourier Transform Coset Indicator Eq Finite Column Tran, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierTransformCosetIndicatorEqFiniteColumnTran.lean

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_af.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulMemOfHatCosetIndNeZero
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_5b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.TwBridge.TopHat
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.TwBridge.TopHat


