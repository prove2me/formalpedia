-- Prove2me | solution 1 for GlobalTheory.VolBr.Model.good_dbl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:01:31.014895+00:00
-- url     : https://prove2.me/submissions/1ba67fba-e3f8-4943-a343-40009ab75652

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_86.hex_77.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNefHermitianTwistingSheaf
import Theorems.hex_2b.hex_7a.Thm_GlobalTheory_VolBr_Model_unitAt_zpow
import Theorems.hex_db.hex_88.Thm_GlobalTheory_VolBr_Model_loc_dbl
import Theorems.hex_29.hex_fe.Thm_GlobalTheory_VolBr_Model_unitAt_div
import Theorems.hex_d3.hex_5c.Thm_GlobalTheory_VolBr_Model_mem_Bl
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_Cartier_mem_nonzeroLocus_iff
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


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
variable (A : HermLB p) (u : A.B.Sec) (hu : genericPoint X ∈ nonzeroLocus u)
variable {A u hu}
namespace GlobalTheory.VolBr.Model
theorem _root_.solution {D : ℕ} (hA : IsAmpleLB A.B) (hN : A.IsNef D) (hs : u ∈ A.smallSec) {v : A.B.Sec} (hv : v ∈ A.smallSec)
    (hv0 : genericPoint X ∈ nonzeroLocus v) (hc : ∀ x, x ∈ nonzeroLocus u ∨ x ∈ nonzeroLocus v) :
    ∃ t, (∀ i (h : genericPoint X ∈ A.B.U i), t * ratOfSec u hu i = fnOf _ h (v.f i)) ∧ (dbl A u hu).Good D 2 1 t := by
  obtain ⟨c, hc0⟩ := exists_chart A.isLB (genericPoint X)
  have ht : ∀ i (h : genericPoint X ∈ A.B.U i),
      ((ratOfSec v hv0 c : X.functionField) / ratOfSec u hu c) * ratOfSec u hu i = fnOf _ h (v.f i) := by
    intro i h
    have := (ratOfSec u hu c).ne_zero
    rw [← val_ratOfSec (hs := hv0) h, isRatSec_ratOfSec u hu i c ⟨h, hc0⟩, isRatSec_ratOfSec v hv0 i c ⟨h, hc0⟩]
    field_simp
  have h1 : ∀ i (h : genericPoint X ∈ A.B.U i), 1 * (ratOfSec u hu i : X.functionField) = fnOf _ h (u.f i) :=
    fun i h => (one_mul _).trans (val_ratOfSec h)
  refine ⟨_, ht, hA, hN, two_pos, mem_Bl hs h1 0 1 rfl, one_ne_zero, mem_Bl hv ht (-1) _ rfl,
    div_ne_zero (Units.ne_zero _) (Units.ne_zero _), fun x i j hi hj g hg h => ?_⟩
  rw [loc_dbl _ (-1) _ rfl, ht j (gen_mem hj)] at h
  rcases hc x with hx | hx
  · rw [loc_dbl _ 0 1 rfl, h1 j (gen_mem hj), zpow_zero, mul_one, div_eq_mul_inv]
    exact hg.mul ((unitAt_fnOf_iff hj _ _).2 ((mem_nonzeroLocus_iff u j hj).1 hx)).inv.regAt
  · have hw := ((unitAt_fnOf_iff hj (gen_mem hj) _).2 ((mem_nonzeroLocus_iff v j hj).1 hx)).mul
      (unitAt_zpow (unitAt_div (u := u) (hu := hu) hi hj) (-1))
    have := h.mul hw.inv.regAt
    rwa [mul_div_right_comm, mul_inv_cancel_right₀ hw.ne_zero] at this
end GlobalTheory.VolBr.Model
