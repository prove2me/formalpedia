-- Prove2me | solution 1 for GlobalTheory.Forms.exists_log_of_bimul_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:40:46.462732+00:00
-- url     : https://prove2.me/submissions/1cff9524-dcf3-4328-8ff8-c727381d168b

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Theorems.hex_ae.hex_69.Thm_GlobalTheory_Forms_exists_log_of_bimul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {O : Type*} [CommRing O] [StarRing O] {X : Type*} [AddCommGroup X] [Module O X]
namespace GlobalTheory.Forms
theorem _root_.solution {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.Free ℤ O] (t : X → X → ℂ) (h₀ : ∀ y x, t y x ≠ 0)
    (h₂ : ∀ y x x', t y (x + x') = t y x * t y x') (hs : ∀ y x, t y x = t x y)
    (hb : ∀ (a : O) y x, t (a • y) x = t y (star a • x)) :
    ∃ T : X →ₗ[ℤ] X →ₗ[ℤ] ℂ, (∀ y x, T y x = T x y) ∧
      (∀ (a : O) y x, T (a • y) x = T y (star a • x)) ∧
      ∀ y x, t y x = Complex.exp (2 * Real.pi * Complex.I * T y x) :=
  exists_log_of_bimul hw (fun y x => Units.mk0 (t y x) (h₀ y x))
    (fun y x x' => Units.ext (h₂ y x x')) (fun y x => Units.ext (hs y x))
    fun a y x => Units.ext (hb a y x)
end GlobalTheory.Forms
