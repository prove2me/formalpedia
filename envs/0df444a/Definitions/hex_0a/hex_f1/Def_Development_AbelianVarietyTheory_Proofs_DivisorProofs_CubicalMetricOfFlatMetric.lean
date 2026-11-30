-- Prove2me | Definitions.hex_0a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricOfFlatMetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricOfFlatMetric
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:35.113141+00:00
-- url     : https://prove2.me/theorems/0af1fc19-ef55-56b1-9023-75801f9a51f3
-- title:
--   Cubical Metric Of Flat Metric
-- statement:
--   Definitions and structural lemmas for Cubical Metric Of Flat Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricOfFlatMetric.lean

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.NormCubical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
end GlobalTheory.NormCubical


