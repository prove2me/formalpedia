-- Prove2me | solution 1 for GlobalTheory.VolBr.Model.ratVal_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:50:07.723312+00:00
-- url     : https://prove2.me/submissions/b1805446-8a9f-4763-a15e-f26bb8641912

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_86.hex_77.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNefHermitianTwistingSheaf
import Theorems.hex_99.hex_12.Thm_GlobalTheory_VolBr_Model_ratVal_intCast_mul
import Theorems.hex_a7.hex_8f.Thm_GlobalTheory_VolBr_IntExample_ratVal_nat
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.VolBr GlobalTheory.VolBr.Model
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
attribute [local instance] GlobalTheory.VolBr.Model.isIntegral_line
open IntExample
namespace GlobalTheory.VolBr.Model
theorem _root_.solution {σ : k →+* ℂ} (y : CxPts p σ) (n : ℤ) : ratVal (n : X.functionField) y = n := by
  have := (ratVal_intCast_mul (y := y) (unitAt_one _).regAt n).2
  have e := ratVal_nat y 1
  rw [Nat.cast_one, Nat.cast_one] at e
  rwa [mul_one, e, mul_one] at this
end GlobalTheory.VolBr.Model
