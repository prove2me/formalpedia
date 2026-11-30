-- Prove2me | solution 1 for GlobalTheory.K5.Span.toGal_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:50:37.604081+00:00
-- url     : https://prove2.me/submissions/d64b0c4d-117e-4b50-a253-cf44769a3ed3

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_a5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQRootPolyOfFixedGeometricStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IntermediateField
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Span
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.Span
theorem _root_.solution (σ : Ω ≃ₐ[baseField p Ω] Ω) (x : Ω) : toGal σ x = σ x := rfl
end GlobalTheory.K5.Span
