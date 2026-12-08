-- Prove2me | solution 3 for GlobalTheory.K5.Basic.gms_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:46:10.249276+00:00
-- url     : https://prove2.me/submissions/c78ee72c-280b-46ca-8752-0bd2c5d643e5

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Basic
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
theorem solution (T : Tower p Ω) (n : ℕ) : Gms T n n = Gn T n := by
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
  | (try unfold Gms; first | rfl | simp_all | ring | omega | grind | aesop)
