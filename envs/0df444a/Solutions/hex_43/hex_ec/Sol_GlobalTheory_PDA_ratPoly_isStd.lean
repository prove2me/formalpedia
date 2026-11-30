-- Prove2me | solution 1 for GlobalTheory.PDA.ratPoly_isStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:16:44.972983+00:00
-- url     : https://prove2.me/submissions/54ee9a4f-1096-43e0-a4d1-b52db6d1f658

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Theorems.hex_2b.hex_5f.Thm_GlobalTheory_PDA_PDPoly_e_one_mem_ext
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_PDA_PDPoly_e_one_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
open Polynomial TensorProduct
open Classical
namespace GlobalTheory.PDA
theorem _root_.solution : ratPoly.IsStd (dividedPowersBot ℚ) (RatAlgebra.dividedPowers (ratPoly.ext ⊥)) := by
  refine ⟨GlobalTheory.Cris.isDPMorphism_of_eq_bot _ rfl _ _, fun n ↦ ?_⟩
  refine (IsUnit.natCast_factorial_of_algebra (A := ratPoly.P) ℚ n).mul_left_cancel ?_
  rw [factorial_mul_dpow_eq_pow _ (ratPoly.e_one_mem_ext ⊥), ratPoly.e_one_pow]
end GlobalTheory.PDA
