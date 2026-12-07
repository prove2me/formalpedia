-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.height_param_nonneg.c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:43:17.631965+00:00
-- url     : https://prove2.me/submissions/1eba4288-649d-4022-b0ae-3cfefafc1c51

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_70.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightParamNonneg
import Theorems.hex_7e.hex_35.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_height_le_infGL_mul
import Theorems.hex_95.hex_b4.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_rpow_inv_le_one_add
import Theorems.hex_5e.hex_67.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_infinite_place_prod_le
import Theorems.hex_f0.hex_6d.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_dt_infGL_le
import Theorems.hex_66.hex_cb.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_height_product_arith
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d2.hex_c8.Thm_GroundTheory_Automorphic_Reduction_height_nonneg
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.height_param_nonneg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.height_param_nonneg
theorem _root_.solution (hD : D0) : ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ (x : GL (Fin k) (Cinf E)) (g : GA E k) (ξ : Fin k → E), ξ ≠ 0 →
    ht g ξ ≤ B * (1 + ‖(Matrix.of.symm x.val : LieI (InfinitePlace E) k)‖ +
      ‖(Matrix.of.symm x⁻¹.val : LieI (InfinitePlace E) k)‖) ^ N * ht (g * infGL E k x) ξ := by
  obtain ⟨hpos, hmul, -⟩ := hD E k
  refine ⟨(√k * k) ^ (2 * Fintype.card (InfinitePlace E)) * (1 + (k.factorial : ℝ) ^ (2 * Fintype.card (InfinitePlace E))),
    2 * Fintype.card (InfinitePlace E) + k * (2 * Fintype.card (InfinitePlace E)), by positivity, fun x g ξ hξ => ?_⟩
  have hLx : 0 ≤ ‖(Matrix.of.symm x.val : LieI (InfinitePlace E) k)‖ := norm_nonneg _
  have hL : 0 ≤ ‖(Matrix.of.symm x⁻¹.val : LieI (InfinitePlace E) k)‖ := norm_nonneg _
  have hP := infinite_place_prod_le (E := E) (k := k) _ (1 + ‖(Matrix.of.symm x.val : LieI (InfinitePlace E) k)‖ +
      ‖(Matrix.of.symm x⁻¹.val : LieI (InfinitePlace E) k)‖) hL (by linarith)
  have hDx := dt_infGL_le x (1 + ‖(Matrix.of.symm x.val : LieI (InfinitePlace E) k)‖ +
      ‖(Matrix.of.symm x⁻¹.val : LieI (InfinitePlace E) k)‖) (by linarith)
  have hH := height_le_infGL_mul g x hξ
  have hH0 : 0 ≤ Reduction.height (g * infGL E k x) ξ := height_nonneg _ _
  have hDg := hpos g
  have hDx0 := hpos (infGL E k x)
  have hDgr : 0 < Dt g ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hDg _
  have hDxr : 0 < Dt (infGL E k x) ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hDx0 _
  have hR := rpow_inv_le_one_add _ hDx0.le k
  have hT1 : 1 ≤ 1 + ‖(Matrix.of.symm x.val : LieI (InfinitePlace E) k)‖ +
      ‖(Matrix.of.symm x⁻¹.val : LieI (InfinitePlace E) k)‖ := by linarith
  unfold ht
  rw [hmul, Real.mul_rpow hDg.le hDx0.le]
  generalize 1 + ‖(Matrix.of.symm x.val : LieI (InfinitePlace E) k)‖ +
      ‖(Matrix.of.symm x⁻¹.val : LieI (InfinitePlace E) k)‖ = T at hP hDx hT1 ⊢
  generalize Fintype.card (InfinitePlace E) = d at hP hDx ⊢
  generalize (∏ w : InfinitePlace E, (√k * (k * ‖(Matrix.of.symm x⁻¹.val : LieI (InfinitePlace E) k)‖)) ^ w.mult) = P
    at hP hH
  generalize Reduction.height (g * infGL E k x) ξ = H' at hH hH0 ⊢
  generalize Reduction.height g ξ = H at hH ⊢
  generalize Dt (infGL E k x) ^ ((k : ℝ)⁻¹) = Dxr at hDxr hR ⊢
  generalize Dt (infGL E k x) = Dx at hR hDx
  generalize Dt g ^ ((k : ℝ)⁻¹) = Dgr at hDgr ⊢
  have hT0 : 0 ≤ T := by linarith
  have key := height_product_arith hH hP hH0 hDxr.le hR hDx (by positivity) (by positivity)
    (by positivity) (one_le_pow₀ hT1)
  rw [← pow_add] at key
  rw [div_le_iff₀ hDgr, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (mul_pos hDgr hDxr)]
  calc H * (Dgr * Dxr) = (H * Dxr) * Dgr := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right key hDgr.le
end PositivityTheory.AdelicQuotientData.height_param_nonneg
