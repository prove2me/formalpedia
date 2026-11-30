-- Prove2me | Definitions.hex_6d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableTsumComplex
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableTsumComplex
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T02:36:03.399015+00:00
-- url     : https://prove2.me/theorems/6dfcdda0-a1e2-5d55-bba0-7c5d3760ca1a
-- title:
--   Measurable Tsum Complex
-- statement:
--   Definitions and structural lemmas for Measurable Tsum Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableTsumComplex.lean

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace GlobalTheory.UnfoldPartial
open Filter Set GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.DefDoubling
open scoped ENNReal
end GlobalTheory.UnfoldPartial


