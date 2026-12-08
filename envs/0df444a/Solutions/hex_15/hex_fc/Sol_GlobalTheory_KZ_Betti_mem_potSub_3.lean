-- Prove2me | solution 3 for GlobalTheory.KZ.Betti.mem_potSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:21:53.256896+00:00
-- url     : https://prove2.me/submissions/6e5fd837-61e2-4f36-834d-57f4b537b55e

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix
open GlobalTheory GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open GlobalTheory.KZ.Betti
variable {R : Type} [CommRing R]
variable {w : ℕ} {Γ : Subgroup SL(2, ℤ)}
theorem solution {F : ℂ → MvPolynomial (Fin 2) R} : F ∈ potSub R w Γ ↔ F ∈ Pot R w Γ := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold potSub; try unfold Pot; first | tauto | simp_all | grind | aesop)
