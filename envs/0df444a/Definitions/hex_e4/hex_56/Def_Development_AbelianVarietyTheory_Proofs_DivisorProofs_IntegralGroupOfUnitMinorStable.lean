-- Prove2me | Definitions.hex_e4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGroupOfUnitMinorStable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGroupOfUnitMinorStable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:43:04.159587+00:00
-- url     : https://prove2.me/theorems/e456a421-4d05-59de-806b-159f20a8b06f
-- title:
--   Integral Group Of Unit Minor Stable
-- statement:
--   Definitions and structural lemmas for Integral Group Of Unit Minor Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralGroupOfUnitMinorStable.lean

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.FullRankCoinv.UnitMinor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.FullRankCoinv.UnitMinor


