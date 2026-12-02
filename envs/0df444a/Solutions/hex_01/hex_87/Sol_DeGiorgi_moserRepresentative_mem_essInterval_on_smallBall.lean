-- Prove2me | solution 1 for DeGiorgi.moserRepresentative_mem_essInterval_on_smallBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:09:01.086159+00:00
-- url     : https://prove2.me/submissions/009687f5-7389-40e0-8437-b321f8dc570f

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Theorems.hex_1e.hex_3a.Thm_DeGiorgi_solution_integrableOn_unitBall
import Theorems.hex_91.hex_02.Thm_DeGiorgi_ballAverage_mem_Icc_of_ae_bounds
import Theorems.hex_f0.hex_03.Thm_DeGiorgi_moserDyadicAverage_eq
import Theorems.hex_50.hex_2f.Thm_DeGiorgi_moserDyadicRadius_antitone
import Theorems.hex_54.hex_0a.Thm_DeGiorgi_tendsto_moserDyadicAverageLimit
import Theorems.hex_56.hex_49.Thm_DeGiorgi_ball_subset_ball_of_dist_add_lt
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_a5.hex_f9.Thm_DeGiorgi_ae_abs_le_moserHolderNorm_on_smallBall
import Theorems.hex_b3.hex_4d.Thm_DeGiorgi_ae_lower_of_ae_abs_le
import Theorems.hex_41.hex_9e.Thm_DeGiorgi_ae_upper_of_ae_abs_le
import Theorems.hex_06.hex_1f.Thm_DeGiorgi_exists_moserDyadicRadius_near
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_9b.hex_b3.Thm_DeGiorgi_moserDyadicRadius_le_quarter
import Theorems.hex_43.hex_79.Thm_DeGiorgi_moserDyadicRadius_pos
import Theorems.hex_3e.hex_70.Thm_DeGiorgi_smallBall_subset_unitBall
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {c y : E} (hc : c ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    {r : ℝ} (hr : 0 < r) (hrq : r ≤ (1 / 4 : ℝ))
    (hy_half : y ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (hy_ball : y ∈ Metric.ball c r) :
    essInf u (ballMeasure c r) ≤ dyadicBallAverageLimit u y (1 / 4 : ℝ) ∧
      dyadicBallAverageLimit u y (1 / 4 : ℝ) ≤ essSup u (ballMeasure c r) := by
  have hydist : dist y c < r := by
    simpa [dist_eq_norm, norm_sub_rev] using hy_ball
  let δ : ℝ := r - dist y c
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith
  have hδ_le : δ ≤ (1 / 4 : ℝ) := by
    dsimp [δ]
    have hdist_nonneg : 0 ≤ dist y c := dist_nonneg
    linarith
  rcases exists_moserDyadicRadius_near hδ_pos hδ_le with ⟨n, hn_lt, hn_le⟩
  let N : ℕ := n + 1
  let I : Set ℝ := Set.Icc (essInf u (ballMeasure c r)) (essSup u (ballMeasure c r))
  have hclosed : IsClosed I := isClosed_Icc
  have hu_bound :
      ∀ᵐ z ∂ ballMeasure c r, |u z| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
    exact
      ae_abs_le_moserHolderNorm_on_smallBall
        (d := d) hd A hp₀ hsol hInt hc (r := r) hr hrq
  have hu_upper :
      ∀ᵐ z ∂ ballMeasure c r, u z ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ :=
    ae_upper_of_ae_abs_le hu_bound
  have hu_lower :
      ∀ᵐ z ∂ ballMeasure c r, -((C_holder_Moser d / 64) * moserHolderNorm A u p₀) ≤ u z :=
    ae_lower_of_ae_abs_le hu_bound
  have hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) u :=
    ⟨-((C_holder_Moser d / 64) * moserHolderNorm A u p₀), hu_lower⟩
  have hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) u :=
    ⟨(C_holder_Moser d / 64) * moserHolderNorm A u p₀, hu_upper⟩
  have hm_outer :
      ∀ᵐ z ∂ ballMeasure c r, essInf u (ballMeasure c r) ≤ u z := by
    exact ae_essInf_le (μ := ballMeasure c r) (f := u) (hf := hu_bdd_below)
  have hM_outer :
      ∀ᵐ z ∂ ballMeasure c r, u z ≤ essSup u (ballMeasure c r) := by
    exact ae_le_essSup (μ := ballMeasure c r) (f := u) (hf := hu_bdd_above)
  have htail :
      ∀ᶠ k in atTop, dyadicBallAverage u y (1 / 4 : ℝ) k ∈ I := by
    refine (Filter.eventually_ge_atTop N).mono ?_
    intro k hk
    have hrk_le : moserDyadicRadius k ≤ moserDyadicRadius N :=
      moserDyadicRadius_antitone hk
    have hrk_lt : moserDyadicRadius k < δ := by
      exact lt_of_le_of_lt hrk_le hn_lt
    have hsub : Metric.ball y (moserDyadicRadius k) ⊆ Metric.ball c r := by
      have hsum : dist y c + moserDyadicRadius k < r := by
        dsimp [δ] at hrk_lt
        linarith
      exact ball_subset_ball_of_dist_add_lt hsum
    have hu_int_unit : IntegrableOn u (Metric.ball (0 : E) 1) volume :=
      solution_integrableOn_unitBall (d := d) A hsol
    have hu_int_k : IntegrableOn u (Metric.ball y (moserDyadicRadius k)) volume := by
      refine hu_int_unit.mono_set ?_
      exact smallBall_subset_unitBall hy_half (moserDyadicRadius_le_quarter (n := k))
    have hm_inner :
        ∀ᵐ z ∂ ballMeasure y (moserDyadicRadius k), essInf u (ballMeasure c r) ≤ u z :=
      ae_restrict_of_ae_restrict_of_subset hsub hm_outer
    have hM_inner :
        ∀ᵐ z ∂ ballMeasure y (moserDyadicRadius k), u z ≤ essSup u (ballMeasure c r) :=
      ae_restrict_of_ae_restrict_of_subset hsub hM_outer
    have hmem :
        dyadicBallAverage u y (1 / 4 : ℝ) k ∈ I := by
      rw [moserDyadicAverage_eq]
      exact
        (ballAverage_mem_Icc_of_ae_bounds
          (d := d) (u := u) (c := y) (r := moserDyadicRadius k)
          (m := essInf u (ballMeasure c r)) (M := essSup u (ballMeasure c r))
          (moserDyadicRadius_pos (n := k)) hu_int_k hm_inner hM_inner)
    exact hmem
  have hlim :
      dyadicBallAverageLimit u y (1 / 4 : ℝ) ∈ I := by
    exact hclosed.mem_of_tendsto
      (tendsto_moserDyadicAverageLimit (d := d) hd A hp₀ hsol hInt hy_half) htail
  exact hlim
end DeGiorgi
