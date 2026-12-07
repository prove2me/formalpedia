-- Prove2me | solution 2 for GlobalTheory.K5.Span.toGal_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:33:01.921089+00:00
-- url     : https://prove2.me/submissions/402b077c-4bd8-44d1-85b0-f0c26b011781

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
theorem solution (σ : Ω ≃ₐ[baseField p Ω] Ω) (x : Ω) : toGal σ x = σ x := by 
  rfl
