-- Prove2me | solution 3 for GlobalTheory.K5.Span.toGal_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:31:31.640306+00:00
-- url     : https://prove2.me/submissions/cc2bb2eb-48f8-4599-803a-c97c59b0fa91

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toGal; first | rfl | simp_all | ring | omega | grind | aesop)
