-- Prove2me | Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PSqSmulKaehlerMemSpan
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PSqSmulKaehlerMemSpan
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T05:36:27.375641+00:00
-- url     : https://prove2.me/theorems/220e3bc2-d57d-5348-be69-6ba748306403
-- title:
--   PSq Smul Kaehler Mem Span
-- statement:
--   Definitions and structural lemmas for PSq Smul Kaehler Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PSqSmulKaehlerMemSpan.lean

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_9f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostDualTraceDerivationMemSpanValuesStatement
import Definitions.hex_1f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImageStatement
import Definitions.hex_af.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
namespace GlobalTheory.AlmostEt
section Klc
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
end Klc
set_option hygiene false in
local notation "𝒮" => integralClosure (O0 p) Ω
set_option hygiene false in
local notation "𝒟" => KaehlerDifferential.D (O0 p) (integralClosure (O0 p) Ω)
end GlobalTheory.AlmostEt


