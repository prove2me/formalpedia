-- Prove2me | solution 1 for GlobalTheory.PDA.Model.repr_mul_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:16:21.949887+00:00
-- url     : https://prove2.me/submissions/8e14fc3c-d0e7-4f6f-a271-da42a26a9453

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA.Model
theorem _root_.solution (Q : PDPoly B) (p : Q.P) (n : ℕ) : Q.e.repr (p * Q.e (n + 1)) 0 = 0 := by
  have : (Q.e.coord 0) ∘ₗ LinearMap.mulRight B (Q.e (n + 1)) = 0 := by
    refine Q.e.ext fun m ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Q.e_mul, ← nsmul_eq_mul, map_nsmul,
      LinearMap.zero_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
    rw [Finsupp.single_eq_of_ne (by omega), smul_zero]
  exact LinearMap.congr_fun this p
end GlobalTheory.PDA.Model
