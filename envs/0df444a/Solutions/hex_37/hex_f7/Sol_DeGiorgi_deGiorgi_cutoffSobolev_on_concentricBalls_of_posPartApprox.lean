-- Prove2me | solution 1 for DeGiorgi.deGiorgi_cutoffSobolev_on_concentricBalls_of_posPartApprox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:30:34.17816+00:00
-- url     : https://prove2.me/submissions/b1e61eaa-6414-45a0-a6b3-558ac4c53311

import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Theorems.hex_79.hex_cd.Thm_DeGiorgi_C_gns_nonneg
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_85.hex_01.Thm_DeGiorgi_MemW1pWitness_ae_eq_p
import Theorems.hex_d0.hex_2d.Thm_DeGiorgi_MemW1pWitness_weakGrad_norm_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_75.hex_82.Thm_DeGiorgi_deGiorgiCutoffTestGeneral_hasCompactSupport
import Theorems.hex_00.hex_2b.Thm_DeGiorgi_deGiorgiCutoffTestGeneral_tsupport_subset
import Theorems.hex_5d.hex_99.Thm_DeGiorgi_deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPartApprox
import Theorems.hex_40.hex_9d.Thm_DeGiorgi_eq_zero_of_not_mem_tsupport
import Theorems.hex_00.hex_5e.Thm_DeGiorgi_hasCompactSupport_of_tsupport_subset_ball
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_6c.hex_ca.Thm_DeGiorgi_positivePartSub_nonneg
import Theorems.hex_f7.hex_bf.Thm_DeGiorgi_sobolev_of_memW01p_univ
import Theorems.hex_61.hex_9f.Thm_DeGiorgi_zeroExtend_memW01p_p
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
section PreiterationPDE
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d] in
private lemma exists_fderiv_bound_of_contDiff_hasCompactSupport
    {η : E → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_comp : HasCompactSupport η) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ x, ‖fderiv ℝ η x‖ ≤ Cη := by
  obtain ⟨Cη, hCη⟩ :=
    (hη_comp.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
  refine ⟨max Cη 0, le_max_right _ _, ?_⟩
  intro x
  exact le_trans (hCη x) (le_max_left _ _)
private theorem deGiorgi_cutoffSobolev_prepare
    {u η : E → ℝ} {x₀ : E} {s θ : ℝ}
    (hd : 2 < (d : ℝ))
    (_hs : 0 < s)
    (_hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (_hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (_hη_bound : ∀ x, |η x| ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (hvW01 :
      MemW01p 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s)) :
    ∃ hwηθ_real :
      MemW1pWitness (ENNReal.ofReal (2 : ℝ))
        (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s),
      eLpNorm (deGiorgiCutoffTestGeneral η u θ)
          (ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2)))
          (volume.restrict (Metric.ball x₀ s)) ≤
        ENNReal.ofReal (C_gns d 2) *
          eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2
            (volume.restrict (Metric.ball x₀ s)) := by
  classical
  let Ω : Set E := Metric.ball x₀ s
  let μ : Measure E := volume.restrict Ω
  let v : E → ℝ := deGiorgiCutoffTestGeneral η u θ
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_meas : MeasurableSet Ω := measurableSet_ball
  haveI : IsFiniteMeasure μ := by
    dsimp [μ, Ω]
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball hη_sub_ball
  let hwηθ : MemW1pWitness 2 v Ω := Classical.choose hvW01.2
  have hv_tsupport : tsupport v ⊆ Ω :=
    deGiorgiCutoffTestGeneral_tsupport_subset hη_sub_ball
  have hv_comp : HasCompactSupport v :=
    deGiorgiCutoffTestGeneral_hasCompactSupport hη_comp
  have hv_indicator_eq : Ω.indicator v = v := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have hvx0 : v x = 0 := by
        apply eq_zero_of_not_mem_tsupport
        intro hxt
        exact hx (hv_tsupport hxt)
      simp [hx, hvx0]
  have hvW01_real : MemW01p (ENNReal.ofReal (2 : ℝ)) v Ω := by
    simpa using hvW01
  have hwηθ_real : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v Ω := by
    simpa using hwηθ
  let hwηθ_univ_raw :
      MemW1pWitness (ENNReal.ofReal (2 : ℝ)) (Ω.indicator v) Set.univ :=
    zeroExtend_memW1pWitness_p (d := d) hΩ_open (p := 2) (by norm_num) hvW01_real hwηθ_real
  let hwηθ_univ : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v Set.univ :=
    { memLp := by
        simpa [hv_indicator_eq] using hwηθ_univ_raw.memLp
      weakGrad := hwηθ_univ_raw.weakGrad
      weakGrad_component_memLp := hwηθ_univ_raw.weakGrad_component_memLp
      isWeakGrad := by
        simpa [hv_indicator_eq] using hwηθ_univ_raw.isWeakGrad }
  have hvW01_univ : MemW01p (ENNReal.ofReal (2 : ℝ)) v Set.univ := by
    simpa [hv_indicator_eq] using
      zeroExtend_memW01p_p (d := d) hΩ_open (p := 2) (by norm_num) hvW01_real
  let q : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))
  obtain ⟨hwSob, hSob⟩ :=
    sobolev_of_memW01p_univ (d := d) (p := 2) (u := v) (by norm_num) hd hvW01_univ
  have hae_grad :
      hwSob.weakGrad =ᵐ[volume] hwηθ_univ.weakGrad := by
    simpa [Measure.restrict_univ] using
      MemW1pWitness.ae_eq_p (d := d) isOpen_univ (p := 2) (by norm_num) hwSob hwηθ_univ
  have hSob' :
      eLpNorm v q volume ≤
        ENNReal.ofReal (C_gns d 2) *
          eLpNorm (fun x => ‖hwηθ_univ.weakGrad x‖) 2 volume := by
    calc
      eLpNorm v q volume
          ≤ ENNReal.ofReal (C_gns d 2) *
              eLpNorm (fun x => ‖hwSob.weakGrad x‖) 2 volume := by
                simpa [q] using hSob
      _ = ENNReal.ofReal (C_gns d 2) *
            eLpNorm (fun x => ‖hwηθ_univ.weakGrad x‖) 2 volume := by
          congr 1
          exact eLpNorm_congr_ae (hae_grad.fun_comp (‖·‖))
  have hgrad_ext_vec :
      hwηθ_univ.weakGrad = Ω.indicator hwηθ_real.weakGrad := by
    ext x i
    by_cases hx : x ∈ Ω
    · simp [hwηθ_univ, hwηθ_univ_raw, zeroExtend_memW1pWitness_p, hx]
    · simp [hwηθ_univ, hwηθ_univ_raw, zeroExtend_memW1pWitness_p, hx]
  have hgrad_ext :
      (fun x => ‖hwηθ_univ.weakGrad x‖) = Ω.indicator (fun x => ‖hwηθ_real.weakGrad x‖) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hgrad_ext_vec, hx]
    · simp [hgrad_ext_vec, hx]
  have hgrad_restrict :
      eLpNorm (fun x => ‖hwηθ_univ.weakGrad x‖) 2 volume =
        eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ := by
    rw [hgrad_ext, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hΩ_meas]
  have hv_support : Function.support v ⊆ Ω := by
    intro x hx
    exact hv_tsupport (subset_tsupport _ hx)
  have hv_restrict :
      eLpNorm v q μ = eLpNorm v q volume := by
    simpa [μ] using
      (MeasureTheory.eLpNorm_restrict_eq_of_support_subset (μ := volume) (p := q) hv_support)
  have hSob'' :
      eLpNorm v q μ ≤
        ENNReal.ofReal (C_gns d 2) * eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ := by
    calc
      eLpNorm v q μ = eLpNorm v q volume := hv_restrict
      _ ≤ ENNReal.ofReal (C_gns d 2) *
            eLpNorm (fun x => ‖hwηθ_univ.weakGrad x‖) 2 volume := hSob'
      _ = ENNReal.ofReal (C_gns d 2) * eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ := by
            rw [hgrad_restrict]
  exact ⟨hwηθ_real, hSob''⟩
private theorem deGiorgi_cutoffSobolev_superlevelStep
    {u η : E → ℝ} {x₀ : E} {r s θ lam : ℝ}
    (hd : 2 < (d : ℝ))
    (_hr : 0 < r) (hrs : r < s)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s))
    (hθl : θ < lam)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hwηθ_real :
      MemW1pWitness (ENNReal.ofReal (2 : ℝ))
        (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s))
    (hSob'' :
      eLpNorm (deGiorgiCutoffTestGeneral η u θ)
          (ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2)))
          (volume.restrict (Metric.ball x₀ s)) ≤
        ENNReal.ofReal (C_gns d 2) *
          eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2
            (volume.restrict (Metric.ball x₀ s))) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      (C_gns d 2) ^ 2 *
        (∫ x in Metric.ball x₀ s, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
        ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
  classical
  let Ω : Set E := Metric.ball x₀ s
  let B : Set E := Metric.ball x₀ r
  let μ : Measure E := volume.restrict Ω
  let S : Set E := {x | lam < u x}
  let T : Set E := toMeasurable μ S
  let v : E → ℝ := deGiorgiCutoffTestGeneral η u θ
  let q : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hBsubΩ : B ⊆ Ω := Metric.ball_subset_ball (le_of_lt hrs)
  haveI : IsFiniteMeasure μ := by
    dsimp [μ, Ω]
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable μ S
  have hSsubT : S ⊆ T := subset_toMeasurable μ S
  let g : E → ℝ := fun x => |v x| ^ 2
  have hwηθ_memLp2 : MemLp v 2 μ := by
    simpa using hwηθ_real.memLp
  have hgrad_memLp2 : MemLp (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ := by
    simpa using hwηθ_real.weakGrad_norm_memLp
  have hθ_int_B :
      IntegrableOn (fun x => |positivePartSub u θ x| ^ 2) B volume := by
    exact ((hwθ.restrict isOpen_ball hBsubΩ).memLp.integrable_sq).congr
      (Filter.Eventually.of_forall fun x => by simp [sq_abs])
  have hlam_sq_aesm :
      AEStronglyMeasurable (fun x => |positivePartSub u lam x| ^ 2) (volume.restrict B) := by
    have huB_meas :
        AEMeasurable u (volume.restrict B) := by
      exact (hu.restrict isOpen_ball hBsubΩ).memLp.aestronglyMeasurable.aemeasurable
    have hlam_meas :
        AEMeasurable (fun x => positivePartSub u lam x) (volume.restrict B) := by
      simpa [positivePartSub] using
        (huB_meas.sub_const lam).max measurable_const.aemeasurable
    simpa [Real.norm_eq_abs] using (hlam_meas.norm.pow_const (2 : ℕ)).aestronglyMeasurable
  have hleft_int :
      IntegrableOn (fun x => |positivePartSub u lam x| ^ 2) B volume := by
    refine Integrable.mono' hθ_int_B hlam_sq_aesm ?_
    filter_upwards with x
    have hmono : positivePartSub u lam x ≤ positivePartSub u θ x := by
      dsimp [positivePartSub]
      exact max_le_max (by linarith) le_rfl
    have hlam_nonneg : 0 ≤ positivePartSub u lam x := positivePartSub_nonneg
    have hθ_nonneg : 0 ≤ positivePartSub u θ x := positivePartSub_nonneg
    have hsq :
        |positivePartSub u lam x| ^ 2 ≤ |positivePartSub u θ x| ^ 2 := by
      rw [abs_of_nonneg hlam_nonneg, abs_of_nonneg hθ_nonneg]
      nlinarith
    have hlam_sq_nonneg : 0 ≤ |positivePartSub u lam x| ^ 2 := by positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hlam_sq_nonneg] using hsq
  have hg_int :
      IntegrableOn g Ω volume := by
    exact hwηθ_memLp2.integrable_sq.congr
      (Filter.Eventually.of_forall fun x => by simp [g, sq_abs])
  have hgT_int :
      IntegrableOn (T.indicator g) Ω volume := hg_int.indicator hT_meas
  have hpoint :
      ∀ x ∈ B, |positivePartSub u lam x| ^ 2 ≤ T.indicator g x := by
    intro x hxB
    by_cases hxl : lam < u x
    · have hxT : x ∈ T := hSsubT hxl
      have hηx : η x = 1 := hη_eq_one x hxB
      have hvx : v x = positivePartSub u θ x := by
        simp [v, deGiorgiCutoffTestGeneral, hηx]
      have hmono : positivePartSub u lam x ≤ positivePartSub u θ x := by
        dsimp [positivePartSub]
        gcongr
      have hlam_nonneg : 0 ≤ positivePartSub u lam x := positivePartSub_nonneg
      have hθ_nonneg : 0 ≤ positivePartSub u θ x := positivePartSub_nonneg
      have hsq :
          |positivePartSub u lam x| ^ 2 ≤ |v x| ^ 2 := by
        rw [hvx, abs_of_nonneg hlam_nonneg, abs_of_nonneg hθ_nonneg]
        nlinarith [hmono]
      simpa [g, hxT] using hsq
    · have hzero : positivePartSub u lam x = 0 := by
        have hux : u x - lam ≤ 0 := by linarith
        simp [positivePartSub, max_eq_right hux]
      by_cases hxT : x ∈ T
      · simp [g, hxT, hzero]
        exact sq_nonneg (v x)
      · simp [g, hxT, hzero]
  have hT_nonneg : ∀ x, 0 ≤ T.indicator g x := by
    intro x
    by_cases hxT : x ∈ T
    · simp [g, hxT]
      exact sq_nonneg (v x)
    · simp [g, hxT]
  have hleft_le_T :
      ∫ x in B, |positivePartSub u lam x| ^ 2 ∂volume ≤
        ∫ x in Ω, T.indicator g x ∂volume := by
    have hmonoB :
        ∫ x in B, |positivePartSub u lam x| ^ 2 ∂volume ≤
          ∫ x in B, T.indicator g x ∂volume := by
      refine integral_mono_ae hleft_int (hgT_int.mono_set hBsubΩ) ?_
      refine (ae_restrict_iff' (μ := volume) hB_meas).2 ?_
      filter_upwards with x hx
      exact hpoint x hx
    calc
      ∫ x in B, |positivePartSub u lam x| ^ 2 ∂volume ≤
          ∫ x in B, T.indicator g x ∂volume := hmonoB
      _ ≤ ∫ x in Ω, T.indicator g x ∂volume :=
        setIntegral_mono_set hgT_int (ae_of_all _ hT_nonneg) (ae_of_all _ hBsubΩ)
  have hμT_real :
      (μ.restrict T).real Set.univ = μ.real S := by
    rw [measureReal_restrict_apply_univ]
    exact (measureReal_eq_measureReal_iff (μ := μ) (ν := μ) (s := T) (t := S)).2
      (measure_toMeasurable (μ := μ) S)
  have hq_gt_two : 2 < (d : ℝ) * 2 / ((d : ℝ) - 2) := by
    have hd' : 0 < (d : ℝ) - 2 := by linarith
    have hd0 : 0 < (d : ℝ) := by linarith
    field_simp [hd0.ne', hd'.ne]
    nlinarith
  have htwo_le_q : (2 : ℝ≥0∞) ≤ q := by
    simpa [q] using
      (ENNReal.ofReal_le_ofReal (le_of_lt hq_gt_two) :
        ENNReal.ofReal (2 : ℝ) ≤ ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2)))
  have hq_nonneg : 0 ≤ (d : ℝ) * 2 / ((d : ℝ) - 2) := by
    linarith
  have hq_toReal : q.toReal = (d : ℝ) * 2 / ((d : ℝ) - 2) := by
    simpa [q] using ENNReal.toReal_ofReal hq_nonneg
  have hexp :
      (1 / (2 : ℝ)) - 1 / q.toReal = 1 / (d : ℝ) := by
    rw [hq_toReal]
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hd0, hd2]
    ring
  have hv_memLp_q :
      MemLp v q μ := by
    refine ⟨hwηθ_real.memLp.aestronglyMeasurable, ?_⟩
    have hgrad_lt_top :
        eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ < ∞ :=
      hgrad_memLp2.eLpNorm_lt_top
    have hrhs_lt_top :
        ENNReal.ofReal (C_gns d 2) *
          eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ < ∞ := by
      rw [ENNReal.mul_lt_top_iff]
      exact Or.inl ⟨by simp, hgrad_lt_top⟩
    exact lt_of_le_of_lt hSob'' hrhs_lt_top
  have hv_memLp_q_T :
      MemLp v q (μ.restrict T) := hv_memLp_q.mono_measure Measure.restrict_le_self
  have hv_memLp2_T :
      MemLp v 2 (μ.restrict T) := hwηθ_memLp2.mono_measure Measure.restrict_le_self
  have hcompare_real :
      MeasureTheory.lpNorm v 2 (μ.restrict T) ≤
        MeasureTheory.lpNorm v q (μ.restrict T) *
          ((μ.restrict T).real Set.univ) ^ ((1 / (2 : ℝ)) - 1 / q.toReal) := by
    have hcompare :=
      MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := μ.restrict T) (f := v) htwo_le_q
        hwηθ_real.memLp.aestronglyMeasurable.restrict
    have hexp_nonneg : 0 ≤ (1 / (2 : ℝ)) - 1 / q.toReal := by
      rw [hexp]
      positivity
    have hfactor_ne_top :
        (μ.restrict T) Set.univ ^ ((1 / (2 : ℝ)) - 1 / q.toReal) ≠ ∞ := by
      exact (ENNReal.rpow_lt_top_of_nonneg hexp_nonneg (by finiteness)).ne
    have hrhs_ne_top :
        eLpNorm v q (μ.restrict T) *
            (μ.restrict T) Set.univ ^ ((1 / (2 : ℝ)) - 1 / q.toReal) ≠ ∞ := by
      exact ENNReal.mul_ne_top hv_memLp_q_T.eLpNorm_ne_top hfactor_ne_top
    have hcompare_toReal :
        (eLpNorm v 2 (μ.restrict T)).toReal ≤
          (eLpNorm v q (μ.restrict T) *
            (μ.restrict T) Set.univ ^ ((1 / (2 : ℝ)) - 1 / q.toReal)).toReal :=
      (ENNReal.toReal_le_toReal hv_memLp2_T.eLpNorm_ne_top hrhs_ne_top).2 hcompare
    have hrpow_toReal :
        ((μ.restrict T) Set.univ ^ ((1 / (2 : ℝ)) - 1 / q.toReal)).toReal =
          ((μ.restrict T).real Set.univ) ^ ((1 / (2 : ℝ)) - 1 / q.toReal) := by
      rw [← ENNReal.toReal_rpow]
      rfl
    have hcompare_toReal' := hcompare_toReal
    rw [MeasureTheory.toReal_eLpNorm hv_memLp2_T.aestronglyMeasurable,
      ENNReal.toReal_mul, MeasureTheory.toReal_eLpNorm hv_memLp_q_T.aestronglyMeasurable,
      hrpow_toReal] at hcompare_toReal'
    exact hcompare_toReal'
  have hq_mono_real :
      MeasureTheory.lpNorm v q (μ.restrict T) ≤ MeasureTheory.lpNorm v q μ := by
    rw [← MeasureTheory.toReal_eLpNorm hv_memLp_q_T.aestronglyMeasurable,
      ← MeasureTheory.toReal_eLpNorm hv_memLp_q.aestronglyMeasurable]
    exact ENNReal.toReal_mono hv_memLp_q.eLpNorm_ne_top
      (MeasureTheory.eLpNorm_mono_measure v Measure.restrict_le_self)
  have hgrad_lp :
      MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ =
        (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) ^ (1 / (2 : ℝ)) := by
    simpa [μ] using
      (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
        (μ := μ) (f := fun x => ‖hwηθ_real.weakGrad x‖)
        two_ne_zero ENNReal.ofNat_ne_top hwηθ_real.weakGrad_norm_memLp.aestronglyMeasurable)
  have hSob_real :
      MeasureTheory.lpNorm v q μ ≤
        (C_gns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ := by
    have hgrad_ne_top :
        eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ ≠ ∞ :=
      hgrad_memLp2.eLpNorm_ne_top
    have hrhs_ne_top :
        ENNReal.ofReal (C_gns d 2) *
            eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) hgrad_ne_top
    have hSob_toReal :
        (eLpNorm v q μ).toReal ≤
          (ENNReal.ofReal (C_gns d 2) *
            eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ).toReal :=
      (ENNReal.toReal_le_toReal hv_memLp_q.eLpNorm_ne_top hrhs_ne_top).2 hSob''
    have hC_toReal : (ENNReal.ofReal (C_gns d 2)).toReal = C_gns d 2 :=
      ENNReal.toReal_ofReal (C_gns_nonneg d 2)
    have hSob_toReal' := hSob_toReal
    rw [MeasureTheory.toReal_eLpNorm hv_memLp_q.aestronglyMeasurable,
      ENNReal.toReal_mul, MeasureTheory.toReal_eLpNorm hgrad_memLp2.aestronglyMeasurable,
      hC_toReal] at hSob_toReal'
    exact hSob_toReal'
  have hT_lp_sq :
      ∫ x in T, |v x| ^ 2 ∂μ = (MeasureTheory.lpNorm v 2 (μ.restrict T)) ^ 2 := by
    rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
      (μ := μ.restrict T) (f := v) two_ne_zero ENNReal.ofNat_ne_top
      hv_memLp2_T.aestronglyMeasurable]
    norm_num
    have hnonneg : 0 ≤ ∫ x in T, v x ^ 2 ∂μ := by
      refine integral_nonneg ?_
      intro x
      exact sq_nonneg (v x)
    have hsqrt :
        (∫ x in T, v x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ x in T, v x ^ 2 ∂μ) := by
      rw [Real.sqrt_eq_rpow]
    rw [hsqrt, Real.sq_sqrt hnonneg]
  have hgrad_sq :
      (MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ) ^ 2 =
        ∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume := by
    rw [hgrad_lp]
    have hnonneg :
        0 ≤ ∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume := by
      refine integral_nonneg ?_
      intro x
      positivity
    have hsqrt :
        (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) := by
      rw [Real.sqrt_eq_rpow]
    rw [hsqrt, Real.sq_sqrt hnonneg]
  have hmain_lp :
      MeasureTheory.lpNorm v 2 (μ.restrict T) ≤
        (C_gns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
          (μ.real S) ^ (1 / (d : ℝ)) := by
    calc
      MeasureTheory.lpNorm v 2 (μ.restrict T)
          ≤ MeasureTheory.lpNorm v q (μ.restrict T) *
              ((μ.restrict T).real Set.univ) ^ ((1 / (2 : ℝ)) - 1 / q.toReal) :=
        hcompare_real
      _ = MeasureTheory.lpNorm v q (μ.restrict T) * (μ.real S) ^ (1 / (d : ℝ)) := by
        rw [hμT_real, hexp]
      _ ≤ MeasureTheory.lpNorm v q μ * (μ.real S) ^ (1 / (d : ℝ)) := by
        gcongr
      _ ≤ ((C_gns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ) *
            (μ.real S) ^ (1 / (d : ℝ)) := by
        gcongr
      _ = (C_gns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
            (μ.real S) ^ (1 / (d : ℝ)) := by ring
  have hmain_sq :
      ∫ x in T, |v x| ^ 2 ∂μ ≤
        (C_gns d 2) ^ 2 *
          (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
          (μ.real S) ^ (2 / (d : ℝ)) := by
    have hμ_nonneg : 0 ≤ μ.real S := measureReal_nonneg
    have hnonneg_left : 0 ≤ MeasureTheory.lpNorm v 2 (μ.restrict T) := MeasureTheory.lpNorm_nonneg
    have hnonneg_right :
        0 ≤ (C_gns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
          (μ.real S) ^ (1 / (d : ℝ)) := by
      have hpow_nonneg : 0 ≤ (μ.real S) ^ (1 / (d : ℝ)) := Real.rpow_nonneg hμ_nonneg _
      exact mul_nonneg (mul_nonneg (C_gns_nonneg d 2) MeasureTheory.lpNorm_nonneg) hpow_nonneg
    have hsq :
        (MeasureTheory.lpNorm v 2 (μ.restrict T)) ^ 2 ≤
          ((C_gns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
            (μ.real S) ^ (1 / (d : ℝ))) ^ 2 := by
      nlinarith [hmain_lp]
    calc
      ∫ x in T, |v x| ^ 2 ∂μ = (MeasureTheory.lpNorm v 2 (μ.restrict T)) ^ 2 := hT_lp_sq
      _ ≤ ((C_gns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
                (μ.real S) ^ (1 / (d : ℝ))) ^ 2 := hsq
      _ = (C_gns d 2) ^ 2 *
            (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
            (μ.real S) ^ (2 / (d : ℝ)) := by
          have hpow :
              ((μ.real S) ^ (1 / (d : ℝ))) ^ 2 =
                (μ.real S) ^ (2 / (d : ℝ)) := by
            rw [pow_two, ← Real.rpow_add' hμ_nonneg]
            · ring_nf
            · positivity
          calc
            ((C_gns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
                (μ.real S) ^ (1 / (d : ℝ))) ^ 2
                = (C_gns d 2) ^ 2 *
                    (MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ) ^ 2 *
                    ((μ.real S) ^ (1 / (d : ℝ))) ^ 2 := by
                    ring
            _ = (C_gns d 2) ^ 2 *
                  (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
                  ((μ.real S) ^ (1 / (d : ℝ))) ^ 2 := by
                  rw [hgrad_sq]
            _ = (C_gns d 2) ^ 2 *
                  (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
                  (μ.real S) ^ (2 / (d : ℝ)) := by
                  rw [hpow]
  calc
    ∫ x in B, |positivePartSub u lam x| ^ 2 ∂volume
        ≤ ∫ x in Ω, T.indicator g x ∂volume := hleft_le_T
    _ = ∫ x in T, |v x| ^ 2 ∂μ := by
      rw [show ∫ x in Ω, T.indicator g x ∂volume = ∫ x, T.indicator g x ∂μ by rfl,
        MeasureTheory.integral_indicator hT_meas]
    _ ≤ (C_gns d 2) ^ 2 *
          (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
          (μ.real S) ^ (2 / (d : ℝ)) := hmain_sq
    _ = (C_gns d 2) ^ 2 *
          (∫ x in Metric.ball x₀ s, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
      simp [Ω, μ, S]
end PreiterationPDE
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {x₀ : E} {r s θ lam : ℝ}
    (hd : 2 < (d : ℝ))
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (happroxBallTheta :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - θ)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0)))
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (_hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∃ hwηθ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s),
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        (C_gns d 2) ^ 2 *
          (∫ x in Metric.ball x₀ s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
  let v : E → ℝ := deGiorgiCutoffTestGeneral η u θ
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball hη_sub_ball
  obtain ⟨Cη, hCη, hη_grad_bound⟩ :=
    exists_fderiv_bound_of_contDiff_hasCompactSupport hη hη_comp
  have hvW01 :
      MemW01p 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s) :=
    deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPartApprox
      hs hu hη hη_bound hCη hη_grad_bound hη_sub_ball θ happroxBallTheta
  obtain ⟨hwηθ_real, hSob''⟩ :=
    deGiorgi_cutoffSobolev_prepare (d := d) hd hs hu hη hη_bound hη_sub_ball hvW01
  let hwηθ : MemW1pWitness 2 v (Metric.ball x₀ s) :=
    { memLp := by
        simpa [v] using hwηθ_real.memLp
      weakGrad := hwηθ_real.weakGrad
      weakGrad_component_memLp := by
        simpa using hwηθ_real.weakGrad_component_memLp
      isWeakGrad := by
        simpa [v] using hwηθ_real.isWeakGrad }
  let hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s) :=
    positivePartSub_memW1pWitness_on_ball hs hu θ happroxBallTheta
  refine ⟨hwηθ, ?_⟩
  simpa [v, hwηθ, hwθ] using
    deGiorgi_cutoffSobolev_superlevelStep (d := d) hd hr hrs hu hwθ hθl hη_eq_one
      hwηθ_real hSob''
end DeGiorgi
