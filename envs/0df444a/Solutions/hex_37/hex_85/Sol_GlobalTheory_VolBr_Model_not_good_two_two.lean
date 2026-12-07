-- Prove2me | solution 1 for GlobalTheory.VolBr.Model.not_good_two_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:49:50.484826+00:00
-- url     : https://prove2.me/submissions/c434f20c-68e8-4e31-86da-ae835a01b3b7

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_86.hex_77.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNefHermitianTwistingSheaf
import Theorems.hex_84.hex_6a.Thm_GlobalTheory_VolBr_Model_exists_int_of_regAt
import Theorems.hex_af.hex_ce.Thm_GlobalTheory_VolBr_IntExample_charZero_functionField
import Theorems.hex_fe.hex_34.Thm_GlobalTheory_VolBr_IntExample_loc_eq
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
theorem _root_.solution : ¬ pair.Good 0 1 (2 : ℕ) (2 : ℕ) := fun h => by
  have := charZero_functionField
  obtain ⟨n, hn⟩ := exists_int_of_regAt (f := 1 / (2 : ℕ)) fun x => by
    have hr := h.reg x PUnit.unit PUnit.unit trivial trivial 1 (unitAt_one x).regAt
    erw [loc_eq, loc_eq] at hr
    rw [one_mul, div_self h.s_ne] at hr
    exact hr (unitAt_one x).regAt
  have h2 : ((2 * n : ℤ) : (Sp ℤ).functionField) = (1 : ℤ) := by
    push_cast at *; rw [← hn]; norm_num
  have := Int.cast_injective h2
  omega
end GlobalTheory.VolBr.Model
