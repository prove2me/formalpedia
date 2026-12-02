-- Prove2me | solution 1 for DeGiorgi.crossover_average_abs_sub_average_ball_le_grad_lpNorm_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:24:18.913173+00:00
-- url     : https://prove2.me/submissions/775ec90c-d245-4148-a9f4-56a41dc942ed

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
import Theorems.hex_ba.hex_d5.Thm_DeGiorgi_C_poinc_val_pos
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_d0.hex_2d.Thm_DeGiorgi_MemW1pWitness_weakGrad_norm_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_84.hex_84.Thm_DeGiorgi_eLpNorm_const_average_le
import Theorems.hex_b2.hex_c2.Thm_DeGiorgi_eLpNorm_rescale_to_unitBall
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_32.hex_97.Thm_DeGiorgi_poincare_unitBall_W1p_public
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma rescale_cov_helper_ball {x₀ : E} {R : ℝ} (hR : 0 < R) (f : E → ℝ) :
    ∫ z in Metric.ball (0 : E) 1, f (x₀ + R • z) =
      (R ^ Module.finrank ℝ E)⁻¹ * ∫ x in Metric.ball x₀ R, f x := by
  open scoped Pointwise in
  have hscale := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (x₀ + x))
    (Metric.ball (0 : E) 1) hR
  rw [show R • Metric.ball (0 : E) 1 = Metric.ball (0 : E) R from by
    rw [smul_unitBall hR.ne']
    simp [Real.norm_of_nonneg hR.le]] at hscale
  rw [hscale]
  congr 1
  rw [show Metric.ball x₀ R = (x₀ + ·) '' Metric.ball (0 : E) R from by simp]
  exact ((measurePreserving_add_left volume x₀).setIntegral_image_emb
    (MeasurableEquiv.addLeft x₀).measurableEmbedding f (Metric.ball (0 : E) R)).symm
omit [NeZero d] in
private theorem average_rescale_ball {x₀ : E} {R : ℝ} (hR : 0 < R) (f : E → ℝ) :
    ⨍ z in Metric.ball (0 : E) 1, f (x₀ + R • z) ∂volume =
      ⨍ y in Metric.ball x₀ R, f y ∂volume := by
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : E) 1) := by
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : E) (by norm_num : 0 < (1 : ℝ))).ne'
      measure_ball_lt_top.ne
  have hvol1_ne : volume.real (Metric.ball (0 : E) 1) ≠ 0 := ne_of_gt hvol1_pos
  have hvolR_eq :
      volume.real (Metric.ball x₀ R) =
        volume.real (Metric.ball (0 : E) 1) * R ^ d := by
    simp only [Measure.real]
    rw [MeasureTheory.Measure.addHaar_ball_of_pos volume x₀ hR]
    have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
    rw [ENNReal.toReal_mul, hfin, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
    ring
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq]
  rw [show (∫ z in Metric.ball (0 : E) 1, f (x₀ + R • z) ∂volume) =
      (R ^ d)⁻¹ * ∫ y in Metric.ball x₀ R, f y ∂volume by
        simpa using rescale_cov_helper_ball (x₀ := x₀) (R := R) hR f]
  have hRpow_ne : (R ^ d : ℝ) ≠ 0 := pow_ne_zero d hR.ne'
  have hscalar :
      (volume.real (Metric.ball (0 : E) 1))⁻¹ * (R ^ d)⁻¹ =
        (volume.real (Metric.ball x₀ R))⁻¹ := by
    rw [hvolR_eq]
    field_simp [hvol1_ne, hRpow_ne]
  calc
    (volume.real (Metric.ball (0 : E) 1))⁻¹ *
        ((R ^ d)⁻¹ * ∫ y in Metric.ball x₀ R, f y ∂volume)
        = ((volume.real (Metric.ball (0 : E) 1))⁻¹ * (R ^ d)⁻¹) *
            ∫ y in Metric.ball x₀ R, f y ∂volume := by ring
    _ = (volume.real (Metric.ball x₀ R))⁻¹ * ∫ y in Metric.ball x₀ R, f y ∂volume := by
          rw [hscalar]
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
omit [NeZero d] in
private theorem unitBall_average_abs_le_lpNorm_two
    {f : E → ℝ}
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : E) 1))) :
    ⨍ z in Metric.ball (0 : E) 1, |f z| ∂volume ≤
      (volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) *
        MeasureTheory.lpNorm f 2 (volume.restrict (Metric.ball (0 : E) 1)) := by
  let B1 : Set E := Metric.ball (0 : E) 1
  let μ1 : Measure E := volume.restrict B1
  haveI : IsFiniteMeasure μ1 := by
    simpa [μ1] using
      (show IsFiniteMeasure (volume.restrict B1) from by
        rw [isFiniteMeasure_restrict]
        exact measure_ball_lt_top.ne)
  have hAbs_memLp : MemLp (fun z => |f z|) 2 μ1 := by
    simpa [B1, μ1, Real.norm_eq_abs] using hf.norm
  have h_one_le_two : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) := by
    norm_num
  have hAbs_int : Integrable (fun z => |f z|) μ1 :=
    hAbs_memLp.integrable h_one_le_two
  have havg_nonneg : 0 ≤ ⨍ z in B1, |f z| ∂volume := by
    rw [MeasureTheory.setAverage_eq]
    refine mul_nonneg ?_ ?_
    · positivity
    · exact MeasureTheory.setIntegral_nonneg measurableSet_ball fun z hz ↦ abs_nonneg _
  have hconst_e :
      eLpNorm (fun _ : E => ⨍ z in B1, |f z| ∂volume) 2 μ1 ≤
        eLpNorm (fun z => |f z|) 2 μ1 := by
    simpa using
      (eLpNorm_const_average_le (μ := μ1) (p := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num) hAbs_int)
  have hconst_lp :
      MeasureTheory.lpNorm (fun _ : E => ⨍ z in B1, |f z| ∂volume) 2 μ1 ≤
        MeasureTheory.lpNorm (fun z => |f z|) 2 μ1 := by
    have htoReal := ENNReal.toReal_mono hAbs_memLp.eLpNorm_ne_top hconst_e
    simpa [MeasureTheory.toReal_eLpNorm aestronglyMeasurable_const,
      MeasureTheory.toReal_eLpNorm hAbs_memLp.aestronglyMeasurable] using htoReal
  have hconst_real :
      (⨍ z in B1, |f z| ∂volume) * (volume.real B1) ^ ((1 : ℝ) / 2) ≤
        MeasureTheory.lpNorm f 2 μ1 := by
    calc
      (⨍ z in B1, |f z| ∂volume) * (volume.real B1) ^ ((1 : ℝ) / 2)
          = MeasureTheory.lpNorm (fun _ : E => ⨍ z in B1, |f z| ∂volume) 2 μ1 := by
              rw [MeasureTheory.lpNorm_const' (μ := μ1) (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)]
              simp [μ1, B1, abs_of_nonneg havg_nonneg]
      _ ≤ MeasureTheory.lpNorm (fun z => |f z|) 2 μ1 := hconst_lp
      _ = MeasureTheory.lpNorm f 2 μ1 := by
            simpa using (MeasureTheory.lpNorm_fun_abs hf.aestronglyMeasurable (2 : ℝ≥0∞))
  have hvol_nonneg : 0 ≤ volume.real B1 := by
    exact MeasureTheory.measureReal_nonneg
  have hvol_pos : 0 < volume.real B1 := by
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : E) (by norm_num : 0 < (1 : ℝ))).ne'
      measure_ball_lt_top.ne
  have hvol_half_ne : (volume.real B1) ^ ((1 : ℝ) / 2) ≠ 0 := by
    exact (Real.rpow_pos_of_pos hvol_pos _).ne'
  calc
    ⨍ z in B1, |f z| ∂volume
        = ((volume.real B1) ^ ((1 : ℝ) / 2))⁻¹ *
            ((⨍ z in B1, |f z| ∂volume) * (volume.real B1) ^ ((1 : ℝ) / 2)) := by
              field_simp [hvol_half_ne]
    _ ≤ ((volume.real B1) ^ ((1 : ℝ) / 2))⁻¹ * MeasureTheory.lpNorm f 2 μ1 := by
          exact mul_le_mul_of_nonneg_left hconst_real (inv_nonneg.mpr (by positivity))
    _ = (volume.real B1) ^ (-(1 / 2 : ℝ)) * MeasureTheory.lpNorm f 2 μ1 := by
          rw [Real.rpow_neg hvol_nonneg]
private theorem unitBall_sub_average_lpNorm_le_grad_lpNorm_two
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    MeasureTheory.lpNorm
        (fun z => u z - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
        2 (volume.restrict (Metric.ball (0 : E) 1)) ≤
      C_poinc_val d *
        MeasureTheory.lpNorm
          (fun z => ‖hw.weakGrad z‖) 2 (volume.restrict (Metric.ball (0 : E) 1)) := by
  let B1 : Set E := Metric.ball (0 : E) 1
  let μ1 : Measure E := volume.restrict B1
  haveI : IsFiniteMeasure μ1 := by
    simpa [μ1] using
      (show IsFiniteMeasure (volume.restrict B1) from by
        rw [isFiniteMeasure_restrict]
        exact measure_ball_lt_top.ne)
  have hdev_memLp :
      MemLp (fun z => u z - ⨍ y in B1, u y ∂volume) 2 μ1 := by
    exact hw.memLp.sub (MeasureTheory.memLp_const _)
  have hgrad_memLp :
      MemLp (fun z => ‖hw.weakGrad z‖) 2 μ1 := hw.weakGrad_norm_memLp
  let hw' : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) u B1 :=
    { memLp := by simpa using hw.memLp
      weakGrad := hw.weakGrad
      weakGrad_component_memLp := by
        intro i
        simpa using hw.weakGrad_component_memLp i
      isWeakGrad := hw.isWeakGrad }
  have hunit_e' :
      eLpNorm (fun z => u z - ⨍ y in B1, u y ∂volume) 2 μ1 ≤
        ENNReal.ofReal (C_poinc_val d) *
          eLpNorm (fun z => ‖hw'.weakGrad z‖) 2 μ1 := by
    simpa using
      (poincare_unitBall_W1p_public (d := d) (p := (2 : ℝ)) (by norm_num) (u := u) hw')
  have hunit_e :
      eLpNorm (fun z => u z - ⨍ y in B1, u y ∂volume) 2 μ1 ≤
        ENNReal.ofReal (C_poinc_val d) *
          eLpNorm (fun z => ‖hw.weakGrad z‖) 2 μ1 := by
    simpa [hw'] using hunit_e'
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hCp_nonneg : 0 ≤ C_poinc_val d :=
    le_of_lt (C_poinc_val_pos (d := d) hd_pos)
  have h :=
    ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgrad_memLp.eLpNorm_ne_top)
      hunit_e
  calc
    MeasureTheory.lpNorm (fun z => u z - ⨍ y in B1, u y ∂volume) 2 μ1
        = (eLpNorm (fun z => u z - ⨍ y in B1, u y ∂volume) 2 μ1).toReal := by
            symm
            rw [MeasureTheory.toReal_eLpNorm]
            exact hdev_memLp.aestronglyMeasurable
    _ ≤ (ENNReal.ofReal (C_poinc_val d) *
          eLpNorm (fun z => ‖hw.weakGrad z‖) 2 μ1).toReal := h
    _ = (ENNReal.ofReal (C_poinc_val d)).toReal *
          (eLpNorm (fun z => ‖hw.weakGrad z‖) 2 μ1).toReal := by
            rw [ENNReal.toReal_mul]
    _ = C_poinc_val d * MeasureTheory.lpNorm (fun z => ‖hw.weakGrad z‖) 2 μ1 := by
          rw [ENNReal.toReal_ofReal hCp_nonneg,
            MeasureTheory.toReal_eLpNorm hgrad_memLp.aestronglyMeasurable]
private theorem unitBall_average_abs_sub_average_le_grad_lpNorm_two
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ⨍ z in Metric.ball (0 : E) 1,
        |u z - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume| ∂volume ≤
      Cmo *
        MeasureTheory.lpNorm
          (fun z => ‖hw.weakGrad z‖) 2 (volume.restrict (Metric.ball (0 : E) 1)) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  calc
    ⨍ z in Metric.ball (0 : E) 1,
        |u z - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume| ∂volume
        ≤ (volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) *
            MeasureTheory.lpNorm
              (fun z => u z - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
              2 (volume.restrict (Metric.ball (0 : E) 1)) := by
              exact unitBall_average_abs_le_lpNorm_two
                (hf := hw.memLp.sub (MeasureTheory.memLp_const _))
    _ ≤ (volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) *
          (C_poinc_val d *
            MeasureTheory.lpNorm
              (fun z => ‖hw.weakGrad z‖) 2 (volume.restrict (Metric.ball (0 : E) 1))) := by
            gcongr
            exact unitBall_sub_average_lpNorm_le_grad_lpNorm_two hw
    _ = Cmo *
          MeasureTheory.lpNorm
            (fun z => ‖hw.weakGrad z‖) 2 (volume.restrict (Metric.ball (0 : E) 1)) := by
            ring
omit [NeZero d] in
private theorem average_abs_sub_average_rescale_ball
    {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R) :
    ⨍ z in Metric.ball (0 : E) 1,
        |u (x₀ + R • z) - ⨍ y in Metric.ball x₀ R, u y ∂volume| ∂volume =
      ⨍ x in Metric.ball x₀ R,
        |u x - ⨍ y in Metric.ball x₀ R, u y ∂volume| ∂volume := by
  simpa using
    average_rescale_ball (x₀ := x₀) (R := R) hR
      (fun x => |u x - ⨍ y in Metric.ball x₀ R, u y ∂volume|)
omit [NeZero d] in
private theorem lpNorm_rescale_to_unitBall_two
    {x₀ : E} {R : ℝ} {f : E → ℝ}
    (hR : 0 < R)
    (hBall : MemLp f 2 (volume.restrict (Metric.ball x₀ R)))
    (hUnit : MemLp (fun z => f (x₀ + R • z)) 2 (volume.restrict (Metric.ball (0 : E) 1))) :
    MeasureTheory.lpNorm
        (fun z => f (x₀ + R • z)) 2 (volume.restrict (Metric.ball (0 : E) 1)) =
      R ^ (-(d : ℝ) / 2) *
        MeasureTheory.lpNorm f 2 (volume.restrict (Metric.ball x₀ R)) := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpTop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hE :
      eLpNorm (fun z => f (x₀ + R • z)) 2 (volume.restrict (Metric.ball (0 : E) 1)) =
        ENNReal.ofReal (R⁻¹ ^ ((d : ℝ) / 2)) *
          eLpNorm f 2 (volume.restrict (Metric.ball x₀ R)) := by
    simpa using
      (eLpNorm_rescale_to_unitBall (d := d) (p := (2 : ℝ≥0∞))
        (x₀ := x₀) (R := R) (f := f) hR hp0 hpTop)
  have h_ofReal :
      ENNReal.ofReal
          (MeasureTheory.lpNorm (fun z => f (x₀ + R • z)) 2
            (volume.restrict (Metric.ball (0 : E) 1))) =
        ENNReal.ofReal
          (R ^ (-(d : ℝ) / 2) *
            MeasureTheory.lpNorm f 2 (volume.restrict (Metric.ball x₀ R))) := by
    calc
      ENNReal.ofReal
          (MeasureTheory.lpNorm (fun z => f (x₀ + R • z)) 2
            (volume.restrict (Metric.ball (0 : E) 1)))
          = eLpNorm (fun z => f (x₀ + R • z)) 2
              (volume.restrict (Metric.ball (0 : E) 1)) := by
                simpa using (MeasureTheory.ofReal_lpNorm hUnit)
      _ = ENNReal.ofReal (R⁻¹ ^ ((d : ℝ) / 2)) *
            eLpNorm f 2 (volume.restrict (Metric.ball x₀ R)) := hE
      _ = ENNReal.ofReal (R⁻¹ ^ ((d : ℝ) / 2)) *
            ENNReal.ofReal
              (MeasureTheory.lpNorm f 2 (volume.restrict (Metric.ball x₀ R))) := by
              rw [MeasureTheory.ofReal_lpNorm hBall]
      _ = ENNReal.ofReal
            (R⁻¹ ^ ((d : ℝ) / 2) *
              MeasureTheory.lpNorm f 2 (volume.restrict (Metric.ball x₀ R))) := by
            rw [← ENNReal.ofReal_mul]
            positivity
      _ = ENNReal.ofReal
            (R ^ (-(d : ℝ) / 2) *
              MeasureTheory.lpNorm f 2 (volume.restrict (Metric.ball x₀ R))) := by
            congr 1
            rw [Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
            congr 1
            ring_nf
  have hnonneg :
      0 ≤ R ^ (-(d : ℝ) / 2) *
        MeasureTheory.lpNorm f 2 (volume.restrict (Metric.ball x₀ R)) := by
    have hRpow_nonneg : 0 ≤ R ^ (-(d : ℝ) / 2) := by
      exact Real.rpow_nonneg hR.le _
    exact mul_nonneg hRpow_nonneg MeasureTheory.lpNorm_nonneg
  have h := congrArg ENNReal.toReal h_ofReal
  simpa [ENNReal.toReal_ofReal hnonneg] using h
private theorem rescaled_weakGrad_lpNorm_eq
    {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ R)) :
    let hwR : MemW1pWitness 2 (fun z => u (x₀ + R • z)) (Metric.ball (0 : E) 1) :=
      hw.rescale_to_unitBall (d := d) hR
    MeasureTheory.lpNorm
        (fun z => ‖hwR.weakGrad z‖) 2 (volume.restrict (Metric.ball (0 : E) 1)) =
      R ^ (1 - (d : ℝ) / 2) *
        MeasureTheory.lpNorm
          (fun x => ‖hw.weakGrad x‖) 2 (volume.restrict (Metric.ball x₀ R)) := by
  intro hwR
  have hnorm_eq :
      (fun z => ‖hwR.weakGrad z‖) =
        fun z => R * ‖hw.weakGrad (x₀ + R • z)‖ := by
    ext z
    simp [hwR, MemW1pWitness.rescale_to_unitBall, norm_smul, Real.norm_of_nonneg hR.le]
  rw [hnorm_eq]
  have hBall :
      MemLp (fun x => ‖hw.weakGrad x‖) 2 (volume.restrict (Metric.ball x₀ R)) :=
    hw.weakGrad_norm_memLp
  have hUnit :
      MemLp (fun z => ‖hw.weakGrad (x₀ + R • z)‖) 2
        (volume.restrict (Metric.ball (0 : E) 1)) := by
    have hUnit' :
        MemLp (fun z => R⁻¹ * ‖hwR.weakGrad z‖) 2
          (volume.restrict (Metric.ball (0 : E) 1)) :=
      hwR.weakGrad_norm_memLp.const_mul R⁻¹
    simpa [hwR, MemW1pWitness.rescale_to_unitBall, Pi.smul_apply, smul_eq_mul,
      norm_smul, Real.norm_of_nonneg hR.le, hR.ne', inv_mul_cancel₀,
      mul_comm, mul_left_comm, mul_assoc] using hUnit'
  calc
    MeasureTheory.lpNorm
        (fun z => R * ‖hw.weakGrad (x₀ + R • z)‖) 2
        (volume.restrict (Metric.ball (0 : E) 1))
        = R * MeasureTheory.lpNorm
            (fun z => ‖hw.weakGrad (x₀ + R • z)‖) 2
              (volume.restrict (Metric.ball (0 : E) 1)) := by
                simpa [Pi.smul_def, smul_eq_mul, Real.norm_of_nonneg hR.le] using
                  (MeasureTheory.lpNorm_const_smul (R : ℝ)
                    (fun z => ‖hw.weakGrad (x₀ + R • z)‖)
                    (volume.restrict (Metric.ball (0 : E) 1)) (p := (2 : ℝ≥0∞)))
    _ = R * (R ^ (-(d : ℝ) / 2) *
          MeasureTheory.lpNorm
            (fun x => ‖hw.weakGrad x‖) 2
              (volume.restrict (Metric.ball x₀ R))) := by
            rw [lpNorm_rescale_to_unitBall_two (x₀ := x₀) (R := R) hR hBall hUnit]
    _ = R ^ (1 - (d : ℝ) / 2) *
          MeasureTheory.lpNorm
            (fun x => ‖hw.weakGrad x‖) 2
              (volume.restrict (Metric.ball x₀ R)) := by
            let X : ℝ :=
              MeasureTheory.lpNorm
                (fun x => ‖hw.weakGrad x‖) 2
                  (volume.restrict (Metric.ball x₀ R))
            have hpow :
                R * R ^ (-(d : ℝ) / 2) = R ^ (1 - (d : ℝ) / 2) := by
              have hpow' :
                  (R ^ (1 : ℝ)) ^ (1 : ℝ) * (R ^ (1 : ℝ)) ^ (-(d : ℝ) / 2) =
                    (R ^ (1 : ℝ)) ^ (1 - (d : ℝ) / 2) := by
                rw [← Real.rpow_add (show 0 < R ^ (1 : ℝ) by positivity)]
                congr 1
                ring
              simpa [Real.rpow_one] using hpow'
            have hmul :
                R * (R ^ (-(d : ℝ) / 2) * X) =
                  R ^ (1 - (d : ℝ) / 2) * X := by
              calc
                R * (R ^ (-(d : ℝ) / 2) * X)
                    = (R * R ^ (-(d : ℝ) / 2)) * X := by ring
                _ = R ^ (1 - (d : ℝ) / 2) * X := by rw [hpow]
            simpa [X] using hmul
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ R)) :
    ⨍ x in Metric.ball x₀ R,
        |u x - ⨍ y in Metric.ball x₀ R, u y ∂volume| ∂volume ≤
      Cmo * R ^ (1 - (d : ℝ) / 2) *
        MeasureTheory.lpNorm
          (fun x => ‖hw.weakGrad x‖) 2 (volume.restrict (Metric.ball x₀ R)) := by
  let hwR : MemW1pWitness 2 (fun z => u (x₀ + R • z)) (Metric.ball (0 : E) 1) :=
    hw.rescale_to_unitBall (d := d) hR
  have havg_rescale :
      ⨍ z in Metric.ball (0 : E) 1, u (x₀ + R • z) ∂volume =
        ⨍ y in Metric.ball x₀ R, u y ∂volume := by
    simpa using average_rescale_ball (x₀ := x₀) (R := R) hR u
  have hunit_avg :
      ⨍ z in Metric.ball (0 : E) 1,
          |u (x₀ + R • z) - ⨍ y in Metric.ball x₀ R, u y ∂volume| ∂volume ≤
        Cmo *
          MeasureTheory.lpNorm
            (fun z => ‖hwR.weakGrad z‖) 2
              (volume.restrict (Metric.ball (0 : E) 1)) := by
    simpa [havg_rescale, hwR] using
      (unitBall_average_abs_sub_average_le_grad_lpNorm_two
        (u := fun z => u (x₀ + R • z)) hwR)
  calc
    ⨍ x in Metric.ball x₀ R,
        |u x - ⨍ y in Metric.ball x₀ R, u y ∂volume| ∂volume
        = ⨍ z in Metric.ball (0 : E) 1,
            |u (x₀ + R • z) - ⨍ y in Metric.ball x₀ R, u y ∂volume| ∂volume := by
            symm
            exact average_abs_sub_average_rescale_ball (u := u) (x₀ := x₀) (R := R) hR
    _ ≤ Cmo *
          MeasureTheory.lpNorm
            (fun z => ‖hwR.weakGrad z‖) 2
              (volume.restrict (Metric.ball (0 : E) 1)) := hunit_avg
    _ = Cmo * (R ^ (1 - (d : ℝ) / 2) *
          MeasureTheory.lpNorm
            (fun x => ‖hw.weakGrad x‖) 2
              (volume.restrict (Metric.ball x₀ R))) := by
            rw [rescaled_weakGrad_lpNorm_eq (u := u) (x₀ := x₀) (R := R) hR hw]
    _ = Cmo * R ^ (1 - (d : ℝ) / 2) *
          MeasureTheory.lpNorm
            (fun x => ‖hw.weakGrad x‖) 2
              (volume.restrict (Metric.ball x₀ R)) := by
            ring
end DeGiorgi
