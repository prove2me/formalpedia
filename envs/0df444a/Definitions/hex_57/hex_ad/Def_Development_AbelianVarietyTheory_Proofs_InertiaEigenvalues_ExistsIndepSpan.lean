-- Prove2me | Definitions.hex_57.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndepSpan
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndepSpan
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:11.705917+00:00
-- url     : https://prove2.me/theorems/57ad8ef0-21de-4a7f-9a7d-b963739daaeb
-- title:
--   Exists Indep Span
-- statement:
--   Definitions and structural lemmas for Exists Indep Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIndepSpan.lean

import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndependentSpanDual
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]
end GlobalTheory.IndependentSpanDual


