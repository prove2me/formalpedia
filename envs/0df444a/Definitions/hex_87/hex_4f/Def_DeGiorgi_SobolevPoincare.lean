-- Prove2me | Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
-- name    : DeGiorgi_SobolevPoincare
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:31:36.761793+00:00
-- url     : https://prove2.me/theorems/874fbbfc-2e6c-585b-a73c-394bb2af58f2
-- title:
--   Sobolev Poincare
-- statement:
--   Definitions and structural lemmas for Sobolev Poincare, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevPoincare.lean

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_f3.hex_4f.Def_DeGiorgi_BallExtensionEstimates
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Theorems.hex_32.hex_cd.Thm_DeGiorgi_HasWeakPartialDeriv_of_contDiff
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def C_extensionGrad (d : ℕ) [NeZero d] (p : ℝ) : ℝ≥0∞ :=
  1 + C_unitBallExtensionGrad d p * (ENNReal.ofReal (C_poinc_val d) + 1)
noncomputable def C_sobolevPoincare (d : ℕ) [NeZero d] (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C_gns d p) * C_extensionGrad d p
noncomputable def memW1pWitness_sub_const_unitBall
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1))
    (c : ℝ) :
    MemW1pWitness (ENNReal.ofReal p) (fun x => u x - c) (Metric.ball (0 : E) 1) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top.lt_top⟩
  refine
    { memLp := hw.memLp.sub (memLp_const c)
      weakGrad := hw.weakGrad
      weakGrad_component_memLp := hw.weakGrad_component_memLp
      isWeakGrad := ?_ }
  intro i φ hφ hφ_supp hφ_sub
  let ei : E := EuclideanSpace.single i (1 : ℝ)
  have hkey := hw.isWeakGrad i φ hφ hφ_supp hφ_sub
  have hconst :
      HasWeakPartialDeriv i (fun _ : E => (0 : ℝ)) (fun _ : E => c)
        (Metric.ball (0 : E) 1) := by
    simpa [ei] using
      (HasWeakPartialDeriv.of_contDiff (Ω := Metric.ball (0 : E) 1) (i := i)
        (f := fun _ : E => c) isOpen_ball contDiff_const)
  have hconst_zero :
      ∫ x in Metric.ball (0 : E) 1, c * (fderiv ℝ φ x) ei = 0 := by
    simpa using hconst φ hφ hφ_supp hφ_sub
  have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
    (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
      continuous_const
  have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
    hφ_supp.fderiv_apply (𝕜 := ℝ) ei
  have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei)
      (volume.restrict (Metric.ball (0 : E) 1)) := by
    have hu_loc : LocallyIntegrable u (volume.restrict (Metric.ball (0 : E) 1)) :=
      hw.memLp.locallyIntegrable (by
        rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hp))
    simpa [smul_eq_mul] using
      hu_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
  have hc_int : Integrable (fun x => c * (fderiv ℝ φ x) ei)
      (volume.restrict (Metric.ball (0 : E) 1)) :=
    (hderiv_cont.integrable_of_hasCompactSupport hderiv_supp).const_mul c
  have hsub_fun :
      (fun x => (u x - c) * (fderiv ℝ φ x) ei) =
        (fun x => u x * (fderiv ℝ φ x) ei - c * (fderiv ℝ φ x) ei) := by
    ext x
    ring
  rw [hsub_fun, integral_sub hu_int hc_int, hkey, hconst_zero]
  simp
noncomputable def smooth_memW1pWitness_unitBall
    {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ))
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1) := by
  let _ := hp
  let _ := hpd
  set B := Metric.ball (0 : E) 1
  set G : E → E := fun x => WithLp.toLp 2
    (fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1))
  refine
    { memLp := ?_
      weakGrad := G
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · -- Continuous on compact closedBall → bounded → MemLp ⊤ → MemLp p
    have hfin : IsFiniteMeasure (volume.restrict B) := by
      constructor; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top
    have hcont := hu.continuous
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) 1).image_of_continuousOn
      hcont.continuousOn).isBounded.exists_norm_le
    have hbound : ∀ᵐ x ∂(volume.restrict B), ‖u x‖ ≤ C := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hC _ ⟨x, ball_subset_closedBall hx, rfl⟩
    exact (memLp_top_of_bound (hcont.aestronglyMeasurable.restrict (s := B)) C hbound).mono_exponent
      le_top
  · intro i
    have hfin : IsFiniteMeasure (volume.restrict B) := by
      constructor; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top
    have hcont_i : Continuous (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) :=
      (hu.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) 1).image_of_continuousOn
      hcont_i.continuousOn).isBounded.exists_norm_le
    have hbound : ∀ᵐ x ∂(volume.restrict B), ‖(fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) x‖ ≤ C := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hC _ ⟨x, ball_subset_closedBall hx, rfl⟩
    exact (memLp_top_of_bound (hcont_i.aestronglyMeasurable.restrict (s := B)) C hbound).mono_exponent
      le_top
  · intro i
    simpa [G, PiLp.toLp_apply] using
      HasWeakPartialDeriv.of_contDiff (d := d) (Ω := B) (i := i)
        isOpen_ball (hu.of_le (by norm_cast))
end DeGiorgi


