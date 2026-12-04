-- Prove2me | Definitions.hex_d4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralLeftCosetShellIntegrandEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralLeftCosetShellIntegrandEqZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:06:11.274562+00:00
-- url     : https://prove2.me/theorems/d49f580d-9930-553d-9b34-f723ecc38a8d
-- title:
--   Set Integral Left Coset Shell Integrand Eq Zero
-- statement:
--   Definitions and structural lemmas for Set Integral Left Coset Shell Integrand Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralLeftCosetShellIntegrandEqZero.lean

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instMeasMat
open GlobalTheory.IndefiniteRowSideFullHecke.ScaledIntegerPeriodic
noncomputable section
namespace GlobalTheory.ShellPiece
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.ShellPiece
end


