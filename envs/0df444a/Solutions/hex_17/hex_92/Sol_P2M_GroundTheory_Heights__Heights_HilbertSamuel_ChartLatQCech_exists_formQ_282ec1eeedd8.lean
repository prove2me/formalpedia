-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_formQ_282ec1eeedd8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:10.946854+00:00
-- url     : https://prove2.me/submissions/793985d1-cb94-4d52-8612-19b9e0c18f4c

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
import Theorems.hex_06.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_homog_cmq_a915c8af2514
import Theorems.hex_d8.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_aeval_cmq_07debb564a12
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_ca.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mul_e9cf23a6149a
import Theorems.hex_00.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_C_081f4129bd92
import Theorems.hex_5b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_X_15a021df7335
import Theorems.hex_b7.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_add_731519ef083f
import Theorems.hex_6e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_mul_21358e050720
import Theorems.hex_63.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_pow_add_a2d201265ddb
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
theorem _root_.solution (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {r : Ω} (hr : r ∈ chartRingQ y c) :
    ∃ (e : K → ℕ) (F : MRingOver ℚ ι), IsMultiHomog F e ∧ aeval y F = r * ∏ k, y ⟨k, c k⟩ ^ e k := by
  classical
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨k, i⟩, rfl⟩ := hx
    refine ⟨Pi.single k 1, X ⟨k, i⟩, homog_X k i, ?_⟩
    have hprod : ∏ k', y ⟨k', c k'⟩ ^ (Pi.single k 1 : K → ℕ) k' = y ⟨k, c k⟩ := by
      rw [Finset.prod_eq_single k (fun k' _ hk' => by simp [hk'])
        (fun h => absurd (Finset.mem_univ k) h)]
      simp
    rw [hprod, aeval_X]
    field_simp [hc k]
  | algebraMap q =>
    exact ⟨0, C q, homog_C q, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨e1, F1, hF1, hv1⟩ := hx
    obtain ⟨e2, F2, hF2, hv2⟩ := hz
    refine ⟨e1 + e2, F1 * cmq c e2 + F2 * cmq c e1, ?_, ?_⟩
    · refine homog_add (homog_mul hF1 (homog_cmq c e2)) ?_
      rw [add_comm e1 e2]
      exact homog_mul hF2 (homog_cmq c e1)
    · rw [map_add, map_mul, map_mul, hv1, hv2, aeval_cmq, aeval_cmq, prod_pow_add]
      ring
  | mul x z _ _ hx hz =>
    obtain ⟨e1, F1, hF1, hv1⟩ := hx
    obtain ⟨e2, F2, hF2, hv2⟩ := hz
    refine ⟨e1 + e2, F1 * F2, homog_mul hF1 hF2, ?_⟩
    rw [map_mul, hv1, hv2, prod_pow_add]
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
