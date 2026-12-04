-- Prove2me | Definitions.hex_83.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralEquivariantNonzero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralEquivariantNonzero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T18:50:55.483486+00:00
-- url     : https://prove2.me/theorems/8376c953-226a-59b6-b718-d045e08e9605
-- title:
--   Zeta Integral Equivariant Nonzero
-- statement:
--   Definitions and structural lemmas for Zeta Integral Equivariant Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaIntegralEquivariantNonzero.lean

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_7b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableZetaIntegralMatrixSchwartzStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
noncomputable section
namespace GlobalTheory.GJForm
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
end GlobalTheory.GJForm


