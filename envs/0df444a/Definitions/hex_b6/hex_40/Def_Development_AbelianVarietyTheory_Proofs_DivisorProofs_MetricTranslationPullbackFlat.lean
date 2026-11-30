-- Prove2me | Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:16.358186+00:00
-- url     : https://prove2.me/theorems/b6401885-513f-4b6a-8f74-33ee750684c0
-- title:
--   Metric Translation Pullback Flat
-- statement:
--   Definitions and structural lemmas for Metric Translation Pullback Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricTranslationPullbackFlat.lean

import Mathlib
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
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
namespace GlobalTheory.FlatTransl
open Filter Topology
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end GlobalTheory.FlatTransl
namespace GlobalTheory.FlatTransl
end GlobalTheory.FlatTransl


