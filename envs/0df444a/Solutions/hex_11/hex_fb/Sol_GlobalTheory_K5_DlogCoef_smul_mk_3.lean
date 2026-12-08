-- Prove2me | solution 3 for GlobalTheory.K5.DlogCoef.smul_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:50.418655+00:00
-- url     : https://prove2.me/submissions/1f1df746-c30f-4519-ae3c-1a2ef6a37acb

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivativeCyclotomicMul
import Definitions.hex_e6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DlogCoef
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem solution (J : Ideal (On p n)) (a b : On p n) :
    a • (Ideal.Quotient.mk J b) = Ideal.Quotient.mk J (a * b) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Ideal.Quotient.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
