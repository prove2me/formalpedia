-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.arg_C2_on_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:44:58.138136+00:00
-- url     : https://prove2.me/submissions/7e79263f-faef-488c-b848-69ff1c3a57e0

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_25.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_NormIteratedFDerivCompLeOfIsOpen
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_27.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2
import Theorems.hex_a5.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Giv_arg_C2_through_chart
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Giv_eventually_trunc_eq
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03
import Theorems.hex_ea.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_isOpen_Yo_98ca97526c8d
import Theorems.hex_c6.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_symm_mem_Yo_ad344fcd4555
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011
import Theorems.hex_38.hex_2d.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_coordDiv_closed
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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open Metric Set
open scoped ContDiff
open ReciprocityTheory.AnForm.A (Mollifier molli shrink regMax coordDiv limsupExt)
open GroundTheory.Heights₂.Heights.AnalyticLimit
open GroundTheory.Heights₂.Heights.Regular (RegChartData PotentialCharts)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (R : RegChartData A) (ρ : Mollifier D) {η : Fin R.N → X → ℝ} {Cη : ℝ}
    (hcut : R.IsCutoffFamily η Cη) {Kt e : ℝ → ℝ} (hK : Tendsto Kt (𝓝[>] 0) atTop)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (het : ∀ t, 0 < t → t ≤ e t) (i : Fin R.N) (a : Fin A.n)
    {L : Set (Fin D → ℂ)} (hL : IsCompact L)
    (hLs : L ⊆ (A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ R.mid i)) :
    ∃ U : Set (Fin D → ℂ), IsOpen U ∧ L ⊆ U ∧
      ContDiffOn ℝ 2 (fun y => R.ph ((A.chart a).symm y)) U ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ContDiffOn ℝ 2 (fun y => R.phReg ρ (Kt t) t i ((A.chart a).symm y) +
        4 * e t * η i ((A.chart a).symm y)) U) ∧
      TendstoC2On (fun t y => R.phReg ρ (Kt t) t i ((A.chart a).symm y) +
        4 * e t * η i ((A.chart a).symm y)) (fun y => R.ph ((A.chart a).symm y)) L ∧
      ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ L,
        ‖fderiv ℝ (fun y' => R.phReg ρ (Kt t) t i ((A.chart a).symm y') +
            4 * e t * η i ((A.chart a).symm y')) y -
          fderiv ℝ (fun y' => R.ph ((A.chart a).symm y')) y‖ ≤ M * (t + e t) := by
  have hO : IsOpen ((A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ R.mid i)) :=
    (A.chart a).isOpen_inter_preimage_symm (R.isOpen_Yo.inter (R.isOpen_mid i))
  have hP : IsOpen ((R.chart i).target \ coordDiv (R.S i)) :=
    (R.chart i).open_target.sdiff (ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.coordDiv_closed _)
  have hsrc : ∀ y ∈ (A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ R.mid i),
      (A.chart a).symm y ∈ (R.chart i).source := fun y hy => R.mid_subset_source i hy.2.2
  have hTO : ContDiffOn ℝ ∞ (fun y => R.chart i ((A.chart a).symm y))
      ((A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ R.mid i)) := fun y hy => by
    have h := (((R.compat i) a).1 y ⟨hy.1, hsrc y hy⟩).restrictScalars (𝕜 := ℝ)
    exact h.contDiffAt.contDiffWithinAt
  have hTP : MapsTo (fun y => R.chart i ((A.chart a).symm y))
      ((A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ R.mid i))
      ((R.chart i).target \ coordDiv (R.S i)) := fun y hy =>
    ⟨(R.chart i).map_source (hsrc y hy), (R.mem_Yo i _ (hsrc y hy)).1 hy.2.1⟩
  have hu : ContDiffOn ℝ ∞ (R.u i) ((R.chart i).target \ coordDiv (R.S i)) := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have hzs : (R.chart i).symm z ∈ (R.chart i).source := (R.chart i).map_target hz.1
    have h1 := GroundTheory.Heights₂.Heights.Regular.contDiffAt_comp_symm_of_smoothOn (R.compat i)
      R.isOpen_Yo R.ph_smooth (R.symm_mem_Yo i hz.1 hz.2) hzs
    rw [(R.chart i).right_inv hz.1] at h1
    exact ((R.q_smooth i).contDiffAt ((R.chart i).open_target.mem_nhds hz.1)).add h1
  have hf : ContDiffOn ℝ ∞ (fun y => R.ph ((A.chart a).symm y))
      ((A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ R.mid i)) :=
    (R.ph_smooth a).mono fun y hy => ⟨hy.1, hy.2.1⟩
  have hg : ContDiffOn ℝ ∞ (fun y => R.q i (R.chart i ((A.chart a).symm y)))
      ((A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ R.mid i)) :=
    (R.q_smooth i).comp hTO fun y hy => (hTP hy).1
  have hH : ContDiffOn ℝ ∞ (fun y => η i ((A.chart a).symm y))
      ((A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ R.mid i)) :=
    (hcut.smooth i a).mono fun y hy => ⟨hy.1, hy.2.2⟩
  have hfeq : ∀ y ∈ (A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ R.mid i),
      R.ph ((A.chart a).symm y) = R.u i (R.chart i ((A.chart a).symm y)) -
        R.q i (R.chart i ((A.chart a).symm y)) := by
    intro y hy
    simp only [RegChartData.u, PotentialCharts.chartFun]
    rw [(R.chart i).left_inv (hsrc y hy)]
    ring
  exact arg_C2_through_chart ρ hO hP hL hLs hTO hTP hu hf hg hH hfeq
    (w := fun t => R.trunc (Kt t) i) (fun Q hQ hQc => eventually_trunc_eq R hK i hQ hQc) he het
end GlobalTheory.CompanionTheory.Ar.Giv
