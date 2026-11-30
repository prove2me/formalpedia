-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_proof_cf728c51e5c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:47:46.842739+00:00
-- url     : https://prove2.me/submissions/01dee57b-9f34-4c1c-a0a5-fdd7de42b7a0

import Mathlib
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc
import Definitions.hex_8a.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcSmooth
import Definitions.hex_0a.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcLeviChart
import Definitions.hex_dc.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcLeviChart
import Theorems.hex_3a.hex_55.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_bregRef_disc_55368f1c9664
import Theorems.hex_13.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_MUc_h_eq_482944ff9a5a
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e4.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticDerivBound_proof_c4dc9482a97a
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_3f.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_ChartBounds_proof_40793fde9b4d
import Theorems.hex_aa.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_GramEntryDeriv_proof_6d21669f8b15
import Theorems.hex_ed.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_proof_6391c2b346d6
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_0c.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombExpand_proof_7b99b1a66983
import Theorems.hex_59.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_proof_fca2b6edb28d
import Theorems.hex_5a.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularizedCurvature_log_norm_pluriharmonic_feca3f777c61
import Theorems.hex_6c.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_InvEntryBound_proof_a14a7dfcd888
import Theorems.hex_06.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_InvEntryDeriv_proof_53682d2e3ca1
import Theorems.hex_7d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_LogDetGramDeriv_proof_744363b5faa9
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_29.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_isOpen_blocks_5f2117e194e0
import Theorems.hex_91.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_proof_93d8103c37be
import Theorems.hex_54.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_proof_39e3e5480b1a
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_54.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_proof_bb0a75628da6
import Theorems.hex_61.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_proof_98f7e1cbdfbe
import Theorems.hex_a4.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_proof_c2870cc35169
import Theorems.hex_9e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_MatrixDetDeriv_proof_956b2a556dd4
import Theorems.hex_44.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MUcSmooth_proof_7d769edb71ce
import Theorems.hex_d8.hex_51.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_analyticAt_disc_bb7de758f467
import Theorems.hex_67.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_fderiv_disc_bac30bfadc28
import Theorems.hex_67.hex_da.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_levi_const_mul_ae21d7509d6e
import Theorems.hex_5c.hex_93.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_proof_de2a4fa6e61a
import Theorems.hex_7a.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_vertFactor_local_f447c4f60e19
import Theorems.hex_9a.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_proof_bc53e692a075
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreDim_proof_78a7cae5f150
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_c9.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_proof_73a4e2c90db9
import Theorems.hex_ce.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartComparison_proof_cb37c5d74969
import Theorems.hex_90.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Regular_CutoffsExist_proof_f4ff773d4377
import Theorems.hex_c1.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Regular_ExpQuadMonomial_proof_22b86a7bc476
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
import Theorems.hex_33.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_proof_27abaefb27c3
import Theorems.hex_f7.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Regular_ImTauBounds_proof_397d8edaeedc
import Theorems.hex_6a.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Regular_KernelPositive_proof_687b7bbd009c
import Theorems.hex_e7.hex_98.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_proof_3bd5ae614b76
import Theorems.hex_ae.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Regular_MollifiedLowerBound_proof_5068d8d26e40
import Theorems.hex_66.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxOscillation_proof_a78a3cff7a91
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03
import Theorems.hex_19.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Regular_Tau0Holomorphic_proof_f5a6b6c21e9e
import Theorems.hex_0e.hex_69.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiffOn_compat
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi levi_comp levi_add_smul levi_re_analytic levi_congr)
open ReciprocityTheory.AnForm.M (IsCompatChart)
open MUcLeviChart NbarLeviChartReg
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace MUcLeviChart
theorem _root_.solution (hS : MUcSmooth.Statement) (hDisc : ConeTangentDisc.Statement)
    (hProj : ProjChartHolo.Statement) : MUcLeviChart.Statement := by
  intro II Ψ _ K _ ι _ Ω _ _ E _ _ D H M w S B p q t hsm z hz u hu k hk
  obtain ⟨γ, hγ0, hγd, hγa, hγm⟩ := hDisc II Ψ K ι Ω E D z hz u hu
  subst hγ0
  have hsrc : M.proj (γ 0) ∈ (S.B.chart k).source := S.B.mid_subset_source k hk
  have hχ := hProj II Ψ K ι Ω E D M (S.B.chart k) (S.B.compat k) γ hγa hγm hsrc
  obtain ⟨G, hGa, hGe⟩ := bregRef_disc hProj D H M S k γ hγa hγm hsrc
  refine ⟨deriv (fun s => S.B.chart k (M.proj (γ s))) 0,
    ⟨γ, rfl, hγd, ?_, hχ.differentiableAt.hasDerivAt⟩, ?_⟩
  · filter_upwards [hγa.eventually_analyticAt, hγm] with s hs1 hs2
    exact ⟨hs1.differentiableAt, hs2⟩
  have hNs : IsSmoothHerm (MUc H S B p q t) := hS II Ψ K ι Ω E D H M w S B p q t hsm
  have hNe := MUc_h_eq D H M S B p q t
  have hSB : ∀ p' ∈ D.SB B, p' ∈ D.S := fun p' hp' => (Finset.mem_filter.1 hp').1
  have hex : ∀ p' ∈ D.SB B, ∃ T : ((Σ k, ι k) → ℂ) → ℂ, AnalyticAt ℂ T (γ 0) ∧ T (γ 0) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (γ 0), y ∈ mcPts (mCoordIdeal D.y) → D.vertFactor p' y = ‖T y‖ :=
    fun p' hp' => vertFactor_local D (hSB p' hp') hz
  choose! T hTa hT0 hTe using hex
  have hTta : AnalyticAt ℂ (fun y => ∏ p' ∈ D.SB B, T p' y) (γ 0) := (D.SB B).analyticAt_fun_prod hTa
  have hTt0 : (∏ p' ∈ D.SB B, T p' (γ 0)) ≠ 0 := Finset.prod_ne_zero_iff.2 hT0
  have hΓa : AnalyticAt ℂ (fun u : Fin 1 → ℂ => γ (u 0)) 0 := analyticAt_disc hγa
  have hΓd : fderiv ℂ (fun u : Fin 1 → ℂ => γ (u 0)) 0 (fun _ => 1) = u := fderiv_disc hγd
  have hχ1 : AnalyticAt ℂ (fun u : Fin 1 → ℂ => S.B.chart k (M.proj (γ (u 0)))) 0 := analyticAt_disc hχ
  have hχd : fderiv ℂ (fun u : Fin 1 → ℂ => S.B.chart k (M.proj (γ (u 0)))) 0 (fun _ => 1) =
      deriv (fun s => S.B.chart k (M.proj (γ s))) 0 := fderiv_disc hχ.differentiableAt.hasDerivAt
  have hG1 : AnalyticAt ℂ (fun u : Fin 1 → ℂ => G (u 0)) 0 := analyticAt_disc hGa
  have hO : {y : (Σ k, ι k) → ℂ | ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0} ∈ 𝓝 (γ 0) := MuRegSmooth.isOpen_blocks.mem_nhds hz.1
  have hlogN : ContDiffAt ℝ 2 (fun y => Real.log ((MUc H S B p q t).h y)) (γ 0) :=
    ((hNs.contDiffAt hO).of_le (WithTop.coe_le_coe.2 le_top)).log ((MUc H S B p q t).pos _ hz.1).ne'
  have hlogA : ContDiffAt ℝ 2 (fun y => Real.log (D.A'.h y)) (γ 0) :=
    ((D.A'_pos.1.contDiffAt hO).of_le (WithTop.coe_le_coe.2 le_top)).log (D.A'.pos _ hz.1).ne'
  have hx0 : S.B.chart k (M.proj (γ 0)) ∈ (S.B.chart k).target := (S.B.chart k).map_source hsrc
  have hcf : ContDiffAt ℝ 2 (S.B.chartFun (S.bregWeight t) k) (S.B.chart k (M.proj (γ 0))) := by
    have hq : ContDiffAt ℝ 2 (S.B.q k) (S.B.chart k (M.proj (γ 0))) :=
      ((S.B.q_smooth k).contDiffAt ((S.B.chart k).open_target.mem_nhds hx0)).of_le (WithTop.coe_le_coe.2 le_top)
    have hφ : ContDiffAt ℝ 2 (S.bregWeight t ∘ (S.B.chart k).symm) (S.B.chart k (M.proj (γ 0))) :=
      ((ReciprocityTheory.AnForm.M.PLAux.contDiffOn_compat (S.B.compat k) isOpen_univ hsm).contDiffAt
        (by simpa using (S.B.chart k).open_target.mem_nhds hx0)).of_le (WithTop.coe_le_coe.2 le_top)
    exact hq.add hφ

  have hγz : Tendsto γ (𝓝 0) (𝓝 (γ 0)) := hγa.continuousAt.tendsto
  have hcont : Tendsto (fun s => M.proj (γ s)) (𝓝 0) (𝓝 (M.proj (γ 0))) :=
    (M.cont (γ 0) hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hγz, hγm⟩)
  have hsrcE : ∀ᶠ s in 𝓝 (0 : ℂ), M.proj (γ s) ∈ (S.B.chart k).source :=
    hcont ((S.B.chart k).open_source.mem_nhds hsrc)
  have hTE : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ p' ∈ D.SB B, γ s ∈ mcPts (mCoordIdeal D.y) →
      D.vertFactor p' (γ s) = ‖T p' (γ s)‖ :=
    hγz.eventually ((Filter.eventually_all_finset _).2 hTe)
  have hE0 : ∀ᶠ s in 𝓝 (0 : ℂ), Real.log ((MUc H S B p q t).h (γ s)) =
      (q : ℝ) * (S.B.chartFun (S.bregWeight t) k (S.B.chart k (M.proj (γ s))) + (-1) * (G s).re) +
        (q : ℝ) * Real.log ‖∏ p' ∈ D.SB B, T p' (γ s)‖ + (p : ℝ) * Real.log (D.A'.h (γ s)) := by
    filter_upwards [hγm, hGe, hsrcE, hTE] with s hsm' hsG hss hsT
    have hvf : ∏ p' ∈ D.SB B, D.vertFactor p' (γ s) = ‖∏ p' ∈ D.SB B, T p' (γ s)‖ := by
      rw [norm_prod]
      exact Finset.prod_congr rfl fun p' hp' => hsT p' hp' hsm'
    have hv0 : 0 < ∏ p' ∈ D.SB B, D.vertFactor p' (γ s) := Finset.prod_pos fun p' hp' =>
      VertFactorPos.proof II Ψ K ι Ω E D p' (hSB p' hp') _ hsm'
    have href := S.ref.pos _ hsm'.1
    have hA := D.A'.pos _ hsm'.1
    have hX : (S.ref.h (γ s) * Real.exp (S.bregWeight t (M.proj (γ s)))) ^ q ≠ 0 :=
      (pow_pos (mul_pos href (Real.exp_pos _)) q).ne'
    have hY : (∏ p' ∈ D.SB B, D.vertFactor p' (γ s)) ^ q ≠ 0 := (pow_pos hv0 q).ne'
    have hZ : D.A'.h (γ s) ^ p ≠ 0 := (pow_pos hA p).ne'
    rw [hNe _ hsm', Real.log_mul (mul_ne_zero hX hY) hZ, Real.log_mul hX hY, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_mul href.ne' (Real.exp_pos _).ne', Real.log_exp, hvf, hsG]
    simp only [Regular.PotentialCharts.chartFun, (S.B.chart k).left_inv hss]
    ring

  set A1 : (Fin 1 → ℂ) → ℝ := fun u => S.B.chartFun (S.bregWeight t) k (S.B.chart k (M.proj (γ (u 0))))
    with hA1def
  set R1 : (Fin 1 → ℂ) → ℝ := fun u => (G (u 0)).re with hR1def
  set L2 : (Fin 1 → ℂ) → ℝ := fun u => Real.log ‖∏ p' ∈ D.SB B, T p' (γ (u 0))‖ with hL2def
  set L3 : (Fin 1 → ℂ) → ℝ := fun u => Real.log (D.A'.h (γ (u 0))) with hL3def
  have hEv : (fun y => Real.log ((MUc H S B p q t).h y)) ∘ (fun u : Fin 1 → ℂ => γ (u 0)) =ᶠ[𝓝 0]
      fun u => (q : ℝ) * (A1 u + (-1) * R1 u) + (q : ℝ) * L2 u + (p : ℝ) * L3 u := by
    have ht : Tendsto (fun u : Fin 1 → ℂ => u 0) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_apply (0 : Fin 1)).tendsto (0 : Fin 1 → ℂ)
    exact ht.eventually hE0
  have hlevL : levi (fun y => Real.log ((MUc H S B p q t).h y)) (γ 0) u =
      levi ((fun y => Real.log ((MUc H S B p q t).h y)) ∘ (fun u : Fin 1 → ℂ => γ (u 0))) 0
        (fun _ => 1) := by
    have h := levi_comp (fun _ => (1 : ℂ)) hΓa hlogN
    rw [hΓd] at h
    exact h.symm
  have hA1c : ContDiffAt ℝ 2 A1 0 := hcf.comp (0 : Fin 1 → ℂ) (hχ1.restrictScalars.contDiffAt (n := 2))
  have hA1l : levi A1 0 (fun _ => 1) = levi (S.B.chartFun (S.bregWeight t) k) (S.B.chart k (M.proj (γ 0)))
      (deriv (fun s => S.B.chart k (M.proj (γ s))) 0) := by
    have h := levi_comp (φ := S.B.chartFun (S.bregWeight t) k) (fun _ => (1 : ℂ)) hχ1 hcf
    rw [hχd] at h
    exact h
  have hR1c : ContDiffAt ℝ 2 R1 0 := by
    have h := (Complex.reCLM.contDiff (n := 2)).contDiffAt.comp (0 : Fin 1 → ℂ)
      (hG1.restrictScalars.contDiffAt (n := 2))
    convert h using 1
    funext u
    simp [hR1def]
  have hR1l : levi R1 0 (fun _ => 1) = 0 := levi_re_analytic hG1 _
  have hL2 := Inter.RegularizedCurvature.log_norm_pluriharmonic (T := fun u : Fin 1 → ℂ => ∏ p' ∈ D.SB B, T p' (γ (u 0)))
    (hTta.comp_of_eq hΓa rfl) hTt0 (fun _ => 1)
  have hL2c : ContDiffAt ℝ 2 L2 0 := hL2.1
  have hL2l : levi L2 0 (fun _ => 1) = 0 := hL2.2
  have hL3c : ContDiffAt ℝ 2 L3 0 := hlogA.comp (0 : Fin 1 → ℂ) (hΓa.restrictScalars.contDiffAt (n := 2))
  have hL3l : levi L3 0 (fun _ => 1) = levi (fun y => Real.log (D.A'.h y)) (γ 0) u := by
    have h := levi_comp (fun _ => (1 : ℂ)) hΓa hlogA
    rw [hΓd] at h
    exact h
  have hf1 : ContDiffAt ℝ 2 (fun u => A1 u + (-1) * R1 u) 0 := hA1c.add (contDiffAt_const.mul hR1c)
  have hq1 : ContDiffAt ℝ 2 (fun u => (q : ℝ) * (A1 u + (-1) * R1 u)) 0 := contDiffAt_const.mul hf1
  have hq12 : ContDiffAt ℝ 2 (fun u => (q : ℝ) * (A1 u + (-1) * R1 u) + (q : ℝ) * L2 u) 0 :=
    hq1.add (contDiffAt_const.mul hL2c)
  rw [hlevL, levi_congr hEv, levi_add_smul (p : ℝ) hq12 hL3c, levi_add_smul (q : ℝ) hq1 hL2c,
    levi_const_mul (q : ℝ) hf1, levi_add_smul (-1) hA1c hR1c, hA1l, hR1l, hL2l, hL3l]
  ring
end MUcLeviChart
end GroundTheory.Heights₂.Heights.NineStatements
