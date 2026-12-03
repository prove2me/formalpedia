-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_local.exists_sncChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T21:23:08.148034+00:00
-- url     : https://prove2.me/submissions/7f65ec2f-47f7-4d53-8eb1-08c10f9f2a11

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_5d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BiholomorphicLiftSystem
import Definitions.hex_9b.hex_d8.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticRecentre
import Theorems.hex_5d.hex_9b.Thm_PositivityTheory_Xgp_c_bm_exists_local_not_top
import Theorems.hex_26.hex_79.Thm_PositivityTheory_Xgp_c_bm_exists_local_imm_chart
import Theorems.hex_0b.hex_8c.Thm_PositivityTheory_Xgp_c_bm_exists_local_inj_of_leftInv
import Theorems.hex_ef.hex_16.Thm_PositivityTheory_Xgp_c_bm_exists_local_analytic_recentre
import Theorems.hex_ee.hex_4e.Thm_PositivityTheory_Xgp_c_bm_exists_local_analytic_uncentre
import Theorems.hex_23.hex_a7.Thm_PositivityTheory_Xgp_c_bm_exists_local_uncentre_recentre
import Theorems.hex_52.hex_51.Thm_PositivityTheory_Xgp_c_bm_exists_local_recentre_mem_ball
import Theorems.hex_59.hex_61.Thm_PositivityTheory_Xgp_c_bm_exists_local_exists_perm
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_43.hex_88.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_isOpen_iff_3d007405dc62
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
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


section
open Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric
open GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
private theorem analyticAt_lift_chart_symm {P : Ideal (MRing ι)} {n : ℕ} (R : AnLogRes P ⊤ n) (B : FinHolAtlas n R.X)
    (hAB : R.A.Compatible B) (k : Fin B.n) (x₀ : R.X) {v : Fin n → ℂ} (hv : v ∈ (B.chart k).target)
    (hU : (B.chart k).symm v ∈ R.U x₀) : AnalyticAt ℂ (fun v' => R.lift x₀ ((B.chart k).symm v')) v := by
  refine analyticAt_pi_iff.mpr fun q => ?_
  obtain ⟨j0, hj0⟩ := R.A.cover ((B.chart k).symm v)
  have hu : (R.A.chart j0) ((B.chart k).symm v) ∈ (R.A.chart j0).target ∩ (R.A.chart j0).symm ⁻¹' R.U x₀ :=
    ⟨(R.A.chart j0).map_source hj0, by simp [Set.mem_preimage, (R.A.chart j0).left_inv hj0, hU]⟩
  have h1 : AnalyticAt ℂ ((fun y => R.lift x₀ y q) ∘ (R.A.chart j0).symm)
      ((R.A.chart j0) ((B.chart k).symm v)) := R.holo x₀ q j0 _ hu
  have h2 : AnalyticAt ℂ ((R.A.chart j0) ∘ (B.chart k).symm) v := hAB.2 k j0 v ⟨hv, hj0⟩
  have h3 : AnalyticAt ℂ (((fun y => R.lift x₀ y q) ∘ (R.A.chart j0).symm) ∘
      ((R.A.chart j0) ∘ (B.chart k).symm)) v :=
    AnalyticAt.comp (g := (fun y => R.lift x₀ y q) ∘ (R.A.chart j0).symm)
      (f := (R.A.chart j0) ∘ (B.chart k).symm) h1 h2
  refine h3.congr ?_
  filter_upwards [((B.chart k).continuousAt_symm hv).preimage_mem_nhds
    ((R.A.chart j0).open_source.mem_nhds hj0)] with v' hv'
  simp [(R.A.chart j0).left_inv hv']
end PositivityTheory.Xgp.c_bm_exists_local
end

set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric
open GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgp.c_bm_exists_local
theorem _root_.solution {P : Ideal (MRing ι)} {n : ℕ} (R : AnLogRes P ⊤ n) (B : FinHolAtlas n R.X)
    (hAB : R.A.Compatible B) (k : Fin B.n) (w₀ : Fin n → ℂ) (hw₀ : w₀ ∈ (B.chart k).target)
    (Bd : Set ((Σ k, ι k) → ℂ)) (Z : Set R.X) (S : Finset (Fin n))
    (hS : ∀ y ∈ (B.chart k).target, ((B.chart k).symm y ∈ Z ↔ ∃ i ∈ S, y i = 0))
    (hZ : ∀ x₀, ∀ x ∈ R.U x₀, R.lift x₀ x ∈ Bd ↔ x ∈ Z) :
    ∃ (ρ : ℝ) (π : Equiv.Perm (Fin n)) (χ : SncChart P n Bd), 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      (∀ w ∈ Metric.ball w₀ ρ, w ∈ (B.chart k).target ∧ (B.chart k).symm w ∈ R.U ((B.chart k).symm w₀)) ∧
      (∀ t, χ.γ t = R.lift ((B.chart k).symm w₀) ((B.chart k).symm (recentre w₀ ρ π t))) ∧
      ∀ i : Fin n, (i : ℕ) < χ.a → π.symm i ∈ S ∧ w₀ (π.symm i) = 0 := by
  classical
  set x₀ := (B.chart k).symm w₀ with hx₀
  have hW : IsOpen ((B.chart k).target ∩ (B.chart k).symm ⁻¹' R.U x₀) :=
    (B.chart k).continuousOn_symm.isOpen_inter_preimage (B.chart k).open_target (R.isOpen_U x₀)
  have hw₀W : w₀ ∈ (B.chart k).target ∩ (B.chart k).symm ⁻¹' R.U x₀ := ⟨hw₀, R.mem_U x₀⟩
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.mp hW w₀ hw₀W
  have hev : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < ρ₀ ∧ ρ ≤ 1 / 2 ∧ ∀ i, w₀ i ≠ 0 → ρ < ‖w₀ i‖ := by
    refine ((eventually_lt_nhds hρ₀).and ((eventually_le_nhds (by norm_num : (0:ℝ) < 1 / 2)).and
      (Filter.eventually_all.mpr fun i => ?_))).filter_mono nhdsWithin_le_nhds
    by_cases hi : w₀ i = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hi h
    · filter_upwards [eventually_lt_nhds (norm_pos_iff.mpr hi)] with ρ h _ using h
  obtain ⟨ρ, ⟨hρρ₀, hρhalf, hρw⟩, hρpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρpos
  obtain ⟨π, hπ⟩ := exists_perm (S.filter fun i => w₀ i = 0)
  have hballW : ∀ w ∈ Metric.ball w₀ ρ, w ∈ (B.chart k).target ∧ (B.chart k).symm w ∈ R.U x₀ :=
    fun w hw => hball₀ (Metric.ball_subset_ball hρρ₀.le hw)
  have hrec : ∀ t ∈ Metric.ball (0 : Fin n → ℂ) 1, recentre w₀ ρ π t ∈ Metric.ball w₀ ρ :=
    fun t ht => recentre_mem_ball w₀ hρ π ht
  let γ : (Fin n → ℂ) → (Σ k, ι k) → ℂ := fun t => R.lift x₀ ((B.chart k).symm (recentre w₀ ρ π t))
  have hanalytic : AnalyticOnNhd ℂ γ (Metric.ball 0 1) := by
    intro t ht
    obtain ⟨hrt, hrU⟩ := hballW _ (hrec t ht)
    exact (analyticAt_lift_chart_symm R B hAB k x₀ hrt hrU).comp (analytic_recentre w₀ ρ π t)
  have hmemP : ∀ t ∈ Metric.ball (0 : Fin n → ℂ) 1, γ t ∈ mcPts P :=
    fun t ht => R.mem x₀ _ (hballW _ (hrec t ht)).2
  have himm : ∀ t ∈ Metric.ball (0 : Fin n → ℂ) 1, ∀ (v : Fin n → ℂ),
      (∃ (c : K → ℂ), (fderiv ℂ γ t) v = torusSmul c (γ t)) → v = 0 := by
    rintro t ht v ⟨c, hcv⟩
    obtain ⟨hrt, hrU⟩ := hballW _ (hrec t ht)
    obtain ⟨j0, hj0⟩ := R.A.cover ((B.chart k).symm (recentre w₀ ρ π t))
    have hopen : IsOpen ((B.chart k).target ∩ (B.chart k).symm ⁻¹' (R.A.chart j0).source) :=
      (B.chart k).continuousOn_symm.isOpen_inter_preimage (B.chart k).open_target (R.A.chart j0).open_source
    have hN : {t' | recentre w₀ ρ π t' ∈ (B.chart k).target ∩ (B.chart k).symm ⁻¹' (R.A.chart j0).source} ∈ 𝓝 t :=
      (analytic_recentre w₀ ρ π t).continuousAt.preimage_mem_nhds (hopen.mem_nhds ⟨hrt, hj0⟩)
    have hfan : AnalyticAt ℂ (fun t' => R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t'))) t :=
      (hAB.2 k j0 _ ⟨hrt, hj0⟩).comp (analytic_recentre w₀ ρ π t)
    have hyt : R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t)) ∈ (R.A.chart j0).target :=
      (R.A.chart j0).map_source hj0
    have hsymm : (R.A.chart j0).symm (R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t))) =
        (B.chart k).symm (recentre w₀ ρ π t) := (R.A.chart j0).left_inv hj0
    have hxU : (R.A.chart j0).symm (R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t))) ∈ R.U x₀ := by
      rw [hsymm]
      exact hrU
    have hL1 : DifferentiableAt ℂ (fun y => R.lift x₀ ((R.A.chart j0).symm y))
        (R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t))) :=
      differentiableAt_pi.mpr fun q => (R.holo x₀ q j0 _ ⟨hyt, hxU⟩).differentiableAt
    have hγeq : γ =ᶠ[𝓝 t] (fun y => R.lift x₀ ((R.A.chart j0).symm y)) ∘
        (fun t' => R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t'))) := by
      filter_upwards [hN] with t' ht'
      simp only [γ, Function.comp_apply, (R.A.chart j0).left_inv ht'.2]
    have hd : fderiv ℂ γ t v = fderiv ℂ (fun y => R.lift x₀ ((R.A.chart j0).symm y))
        (R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t)))
        (fderiv ℂ (fun t' => R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t'))) t v) := by
      rw [hγeq.fderiv_eq, fderiv_comp t hL1 hfan.differentiableAt]
      rfl
    have hu := imm_chart R x₀ j0 _ hyt hxU
      (fderiv ℂ (fun t' => R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t'))) t v) c
      (by rw [← hd, hcv, hsymm])
    have hmemB : R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t)) ∈
        (R.A.chart j0).target ∩ (R.A.chart j0).symm ⁻¹' (B.chart k).source :=
      ⟨hyt, by rw [Set.mem_preimage, hsymm]; exact (B.chart k).map_target hrt⟩
    have hgan : AnalyticAt ℂ (fun y => uncentre w₀ ρ π (B.chart k ((R.A.chart j0).symm y)))
        (R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t))) :=
      (analytic_uncentre w₀ ρ π _).comp (hAB.1 j0 k _ hmemB)
    have hleft : (fun y => uncentre w₀ ρ π (B.chart k ((R.A.chart j0).symm y))) ∘
        (fun t' => R.A.chart j0 ((B.chart k).symm (recentre w₀ ρ π t'))) =ᶠ[𝓝 t] id := by
      filter_upwards [hN] with t' ht'
      simp only [Function.comp_apply, id, (R.A.chart j0).left_inv ht'.2, (B.chart k).right_inv ht'.1,
        uncentre_recentre w₀ hρ π]
    exact inj_of_leftInv hfan.differentiableAt hgan.differentiableAt hleft hu
  have hinj : ∀ t ∈ Metric.ball (0 : Fin n → ℂ) 1, ∀ t' ∈ Metric.ball (0 : Fin n → ℂ) 1, ∀ (c : K → ℂ),
      (∀ (k : K), c k ≠ 0) → γ t = torusSmul c (γ t') → t = t' := by
    intro t ht t' ht' c hc heq
    obtain ⟨hrt, hrU⟩ := hballW _ (hrec t ht)
    obtain ⟨hrt', hrU'⟩ := hballW _ (hrec t' ht')
    obtain ⟨c1, hc1, hc1eq⟩ := R.compat x₀ ((B.chart k).symm (recentre w₀ ρ π t))
      ((B.chart k).symm (recentre w₀ ρ π t)) ⟨hrU, R.mem_U _⟩
    obtain ⟨c2, hc2, hc2eq⟩ := R.compat x₀ ((B.chart k).symm (recentre w₀ ρ π t'))
      ((B.chart k).symm (recentre w₀ ρ π t')) ⟨hrU', R.mem_U _⟩
    have horb : SameOrbit (R.lift ((B.chart k).symm (recentre w₀ ρ π t)) ((B.chart k).symm (recentre w₀ ρ π t)))
        (R.lift ((B.chart k).symm (recentre w₀ ρ π t')) ((B.chart k).symm (recentre w₀ ρ π t'))) := by
      refine ⟨fun k => (c1 k)⁻¹ * c k * c2 k,
        fun k => mul_ne_zero (mul_ne_zero (inv_ne_zero (hc1 k)) (hc k)) (hc2 k), ?_⟩
      funext p
      have h1p := congrFun hc1eq p
      have h2p := congrFun hc2eq p
      have hep : R.lift x₀ ((B.chart k).symm (recentre w₀ ρ π t)) p =
          c p.1 * R.lift x₀ ((B.chart k).symm (recentre w₀ ρ π t')) p := congrFun heq p
      simp only at h1p h2p ⊢
      rw [h2p, h1p] at hep
      calc R.lift ((B.chart k).symm (recentre w₀ ρ π t)) ((B.chart k).symm (recentre w₀ ρ π t)) p
          = (c1 p.1)⁻¹ * (c1 p.1 *
            R.lift ((B.chart k).symm (recentre w₀ ρ π t)) ((B.chart k).symm (recentre w₀ ρ π t)) p) :=
            (inv_mul_cancel_left₀ (hc1 p.1) _).symm
        _ = (c1 p.1)⁻¹ * c p.1 * c2 p.1 *
            R.lift ((B.chart k).symm (recentre w₀ ρ π t')) ((B.chart k).symm (recentre w₀ ρ π t')) p := by
            rw [hep]
            ring
    have hzz := R.inj _ _ (not_top _) horb
    have hrr : recentre w₀ ρ π t = recentre w₀ ρ π t' := by
      have h := congrArg (B.chart k) hzz
      rwa [(B.chart k).right_inv hrt, (B.chart k).right_inv hrt'] at h
    calc t = uncentre w₀ ρ π (recentre w₀ ρ π t) := (uncentre_recentre w₀ hρ π t).symm
      _ = uncentre w₀ ρ π (recentre w₀ ρ π t') := by rw [hrr]
      _ = t' := uncentre_recentre w₀ hρ π t'
  have hbd : ∀ t ∈ Metric.ball (0 : Fin n → ℂ) 1,
      γ t ∈ Bd ↔ ∃ (i : Fin n), (i : ℕ) < (S.filter fun i => w₀ i = 0).card ∧ t i = 0 := by
    intro t ht
    obtain ⟨hrt, hrU⟩ := hballW _ (hrec t ht)
    have hnorm : ∀ i, ‖t i‖ < 1 := fun i => lt_of_le_of_lt (norm_le_pi_norm t i) (mem_ball_zero_iff.mp ht)
    have hrec_i : ∀ i, recentre w₀ ρ π t i = w₀ i + (ρ : ℂ) * t (π i) := fun i => by simp [recentre]
    rw [show γ t = R.lift x₀ ((B.chart k).symm (recentre w₀ ρ π t)) from rfl, hZ x₀ _ hrU, hS _ hrt]
    constructor
    · rintro ⟨i, hiS, hi0⟩
      rw [hrec_i] at hi0
      have hw0 : w₀ i = 0 := by
        by_contra hne
        have h1 : ‖w₀ i‖ = ρ * ‖t (π i)‖ := by
          have e : w₀ i = -((ρ : ℂ) * t (π i)) := eq_neg_of_add_eq_zero_left hi0
          rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
        have h2 : ρ * ‖t (π i)‖ < ρ := by simpa using mul_lt_mul_of_pos_left (hnorm (π i)) hρ
        linarith [hρw i hne]
      have ht0 : t (π i) = 0 := by
        rw [hw0, zero_add] at hi0
        exact (mul_eq_zero.mp hi0).resolve_left (by exact_mod_cast hρ.ne')
      exact ⟨π i, (hπ i).mpr (Finset.mem_filter.mpr ⟨hiS, hw0⟩), ht0⟩
    · rintro ⟨i', hi', ht0⟩
      have hmem : π.symm i' ∈ S.filter (fun i => w₀ i = 0) := (hπ (π.symm i')).mp (by simpa using hi')
      obtain ⟨hS', hw0⟩ := Finset.mem_filter.mp hmem
      refine ⟨π.symm i', hS', ?_⟩
      rw [hrec_i, hw0, Equiv.apply_symm_apply, ht0, mul_zero, zero_add]
  have hale : (S.filter fun i => w₀ i = 0).card ≤ n := by
    simpa using (S.filter fun i => w₀ i = 0).card_le_univ
  refine ⟨ρ, π, ⟨γ, (S.filter fun i => w₀ i = 0).card, hale,
    hanalytic, hmemP, himm, hinj, hbd⟩, hρ, hρhalf, hballW, fun t => rfl, ?_⟩
  intro i hi
  have hmem := (hπ (π.symm i)).mp (by simpa using hi)
  exact Finset.mem_filter.mp hmem
end PositivityTheory.Xgp.c_bm_exists_local
