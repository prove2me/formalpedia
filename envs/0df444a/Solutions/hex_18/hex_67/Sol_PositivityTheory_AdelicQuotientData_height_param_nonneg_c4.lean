-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.height_param_nonneg.c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:09:34.651648+00:00
-- url     : https://prove2.me/submissions/c44e88d4-c70d-4b96-919b-5353d57fa208

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_70.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightParamNonneg
import Theorems.hex_74.hex_5e.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_dt_mul
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a0.hex_0e.Thm_GroundTheory_Automorphic_Reduction_exists_adelicNorm_vecMul_le_mul
import Theorems.hex_4a.hex_ce.Thm_GroundTheory_Automorphic_Reduction_hasFiniteContent_height
import Theorems.hex_d2.hex_c8.Thm_GroundTheory_Automorphic_Reduction_height_nonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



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
theorem _root_.solution (hD : D0) (C : Set (GA E k)) (hC : IsCompact C) :
    ∃ B : ℝ, ∀ c ∈ C, ∀ (g : GA E k) ξ, ξ ≠ 0 → ht (g * c) ξ ≤ B * ht g ξ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun c hc => hc.elim⟩
  obtain ⟨P, hP, hPC⟩ := exists_adelicNorm_vecMul_le_mul hC
  obtain ⟨c₀, -, hc₀⟩ := hC.exists_isMinOn hne (hD E k).2.2.1.continuousOn
  set m := Dt c₀
  have hm : 0 < m := (hD E k).1 c₀
  refine ⟨P / m ^ ((k : ℝ)⁻¹), fun c hc g ξ hξ => ?_⟩
  have hg := (hD E k).1 g
  have hH : Reduction.height (g * c) ξ ≤ P * Reduction.height g ξ := by
    unfold Reduction.height
    rw [Units.val_mul, ← vecMul_vecMul]
    exact hPC c hc _ (hasFiniteContent_height g hξ)
  have hmc : m ≤ Dt c := hc₀ hc
  have hr : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg k)
  have hden : m ^ ((k : ℝ)⁻¹) * Dt g ^ ((k : ℝ)⁻¹) ≤ Dt (g * c) ^ ((k : ℝ)⁻¹) := by
    rw [dt_mul hD, ← Real.mul_rpow hm.le hg.le, mul_comm (Dt g)]
    exact Real.rpow_le_rpow (mul_nonneg hm.le hg.le) (mul_le_mul_of_nonneg_right hmc hg.le) hr
  have h1 : 0 < m ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hm _
  have h2 : 0 < Dt g ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hg _
  unfold ht
  calc Reduction.height (g * c) ξ / Dt (g * c) ^ ((k : ℝ)⁻¹)
      ≤ P * Reduction.height g ξ / (m ^ ((k : ℝ)⁻¹) * Dt g ^ ((k : ℝ)⁻¹)) :=
        div_le_div₀ (mul_nonneg hP.le (height_nonneg g ξ)) hH (mul_pos h1 h2) hden
    _ = P / m ^ ((k : ℝ)⁻¹) * (Reduction.height g ξ / Dt g ^ ((k : ℝ)⁻¹)) := by
        field_simp
end PositivityTheory.AdelicQuotientData.height_param_nonneg
