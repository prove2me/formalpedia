-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResFibreSum_proof_1aa231699e9e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:41:52.07505+00:00
-- url     : https://prove2.me/submissions/1df4ea5b-7878-426e-a9d9-83a926481ddc

import Mathlib
import Definitions.hex_ea.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSumSheet
import Definitions.hex_4f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartImageNull
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_a7.hex_68.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemConePtsIffChartIdeal
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_87.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSum
import Theorems.hex_3f.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_isMultiHomogIdeal_of_mem_minimalPrimes_492ca6c791df
import Theorems.hex_a9.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_mem_zeroLocus_smul_82854fefa391
import Theorems.hex_e6.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resW_mem_fibre_c994b002b123
import Theorems.hex_b0.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resW_injOn_e2057f401c54
import Theorems.hex_ad.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_of_lift_0b7b59024329
import Theorems.hex_6b.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_coneD_null_2669e445a677
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_1c.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_sheet_resW_dd17c9924973
import Theorems.hex_24.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_mem_mcPts_of_conePts_3543f3dc827f
import Theorems.hex_e2.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_notMem_cone_of_notMem_resBad_31bb97bd216e
import Theorems.hex_e9.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_projection_ne_zero_of_not_mem_badLocus_3bd91794f703
import Theorems.hex_98.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_pt_mem_4ca30bf7e3d6
import Theorems.hex_54.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resProj_image_null_of_4ebf506a8a61
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_08.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sameOrbit_of_segre
import Theorems.hex_cd.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sheetIndep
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M ComponentResBridge
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ComponentResFibreSum
theorem _root_.solution (h₁ : ComponentResBadNull.Statement) (hA : ChartDimLt.Statement)
    (hB : ChartRatioImageNull.Statement) : ComponentResFibreSum.Statement := by
  classical
  intro K _ _ ι _ P e L W R Ψ hP hL hW hΨ

  let A : HermLine ι := HermLine.ofWeight (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
  have hA1 : ∀ z, logNorm A 1 z = 1 := fun z => by
    simp [logNorm, A, HermLine.ofWeight, Real.exp_neg]
  have hAs : IsSmoothHerm A := contDiffOn_const
  have hs : IsSectionOn P A 1 := by
    refine ⟨0, fun k => by simp [A, HermLine.ofWeight], fun m hm k => ?_, fun h => ?_⟩
    · rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
      subst hm
      simp
    · exact hP.2.1.1.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  have hWh : IsMultiHomogIdeal W := isMultiHomogIdeal_of_mem_minimalPrimes hP hW

  have hN : volume (resProj R Ψ '' (resBad R Ψ ∩ {x | Ψ (segre (R.pt x)) 0 ≠ 0}) ∪
      {y : Fin e → ℂ | ∃ z ∈ zeroLocus ℂ W, z ∈ ReciprocityTheory.AnForm.R.conePts R.D ∧
        Ψ (segre z) = Fin.cons 1 y}) = 0 :=
    measure_union_null (resProj_image_null_of R Ψ (h₁ K ι P e W R Ψ hP hW hΨ))
      (coneD_null R Ψ hA hB hP hW)
  filter_upwards [compl_mem_ae_iff.mpr hN, sheetIndep K ι P e Ψ L A 1 hP hΨ hL hAs hs] with y hyN hind
  have hy1 : y ∉ resProj R Ψ '' (resBad R Ψ ∩ {x | Ψ (segre (R.pt x)) 0 ≠ 0}) := fun h => hyN (Or.inl h)
  have hy2 : ¬ ∃ z ∈ zeroLocus ℂ W, z ∈ ReciprocityTheory.AnForm.R.conePts R.D ∧ Ψ (segre z) = Fin.cons 1 y :=
    fun h => hyN (Or.inr h)

  have hsub : resW R Ψ '' (resProj R Ψ ⁻¹' {y} \ resBad R Ψ) ⊆ fibre P Ψ y := by
    rintro _ ⟨x, hx, rfl⟩
    have := resW_mem_fibre R Ψ hP hW (projection_ne_zero_of_not_mem_badLocus R Ψ hx.2)
    rwa [show resProj R Ψ x = y from hx.1] at this

  have hzero : ∀ w ∈ fibre P Ψ y, w ∉ resW R Ψ '' (resProj R Ψ ⁻¹' {y} \ resBad R Ψ) →
      sheetDensity P Ψ (pot L) ((mcPts P ∩ zeroLocus ℂ W).indicator fun _ => (1 : ℝ)) y w = 0 := by
    intro w hw hwS
    obtain ⟨-, -, -, hΨw⟩ := hw
    unfold sheetDensity
    split_ifs with hγ
    · rw [Set.indicator_of_notMem, zero_mul]
      rintro ⟨hzP, hzW⟩
      have hseg : segre (hγ.choose y) = w := hγ.choose_spec.1
      have hΨz : Ψ (segre (hγ.choose y)) = Fin.cons 1 y := by rw [hseg]; exact hΨw
      by_cases hzD : hγ.choose y ∈ ReciprocityTheory.AnForm.R.conePts R.D
      · exact hy2 ⟨_, hzW, hzD, hΨz⟩
      · obtain ⟨x, -, hx0, hxy, hxw⟩ := exists_of_lift R Ψ hzP hzW hzD hΨz
        exact hwS ⟨x, ⟨hxy, fun hbad => hy1 ⟨x, ⟨hbad, hx0⟩, hxy⟩⟩, hxw.trans hseg⟩
    · rfl
  rw [finsum_mem_inter_support_eq' _ (fibre P Ψ y) (resW R Ψ '' (resProj R Ψ ⁻¹' {y} \ resBad R Ψ))
    fun w hw => ⟨fun h => by_contra fun h' => hw (hzero w h h'), fun h => hsub h⟩]
  rw [finsum_mem_image ((resW_injOn R Ψ).mono fun x hx => show _ ∧ _ from
    ⟨notMem_cone_of_notMem_resBad R Ψ hx.2, projection_ne_zero_of_not_mem_badLocus R Ψ hx.2⟩)]
  refine finsum_mem_congr rfl fun x hx => ?_
  obtain ⟨γ, hγ, hval⟩ := exists_sheet_resW R Ψ L hP hW hL x hx.2
  rw [show resProj R Ψ x = y from hx.1] at hγ hval
  have hex : ∃ γ, IsSheet P Ψ y (resW R Ψ x) γ := ⟨γ, hγ⟩
  unfold sheetDensity
  rw [dif_pos hex]
  have hc := hex.choose_spec

  have hmem : hex.choose y ∈ mcPts P ∩ zeroLocus ℂ W := by
    refine ⟨hc.2.self_of_nhds.2.1, ?_⟩
    have hseg : segre (hex.choose y) = (Ψ (segre (R.pt x)) 0)⁻¹ • segre (R.pt x) := hc.1
    obtain ⟨c, -, hcz⟩ := sameOrbit_of_segre (pt_mem R x).1 _
      (inv_ne_zero (projection_ne_zero_of_not_mem_badLocus R Ψ hx.2)) hseg
    rw [hcz]
    exact mem_zeroLocus_smul hWh c (mem_mcPts_of_conePts hW (pt_mem R x)).2
  rw [Set.indicator_of_mem hmem, one_mul]
  have := hind _ _ _ hc hγ
  rw [hA1, hA1, one_mul, one_mul] at this
  exact this.trans hval
end ComponentResFibreSum
end GroundTheory.Heights₂.Heights.HilbertSamuel
