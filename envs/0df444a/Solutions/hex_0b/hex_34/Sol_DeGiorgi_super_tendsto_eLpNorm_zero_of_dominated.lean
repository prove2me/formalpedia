-- Prove2me | solution 1 for DeGiorgi.super_tendsto_eLpNorm_zero_of_dominated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:13:03.592089+00:00
-- url     : https://prove2.me/submissions/c6b6e887-0def-427d-a017-7dcf4a222aa8

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {μ : Measure E}
    {F : ℕ → E → ℝ} {H : E → ℝ}
    (hH_memLp : MemLp H 2 μ)
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ H x)
    (hF_ae : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => F n x) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => eLpNorm (F n) 2 μ) Filter.atTop (nhds 0) := by
  have huiH : UnifIntegrable (fun _ : ℕ => H) 2 μ := by
    simpa using
      (MeasureTheory.unifIntegrable_const (p := (2 : ENNReal))
        (by norm_num) (by simp) hH_memLp)
  have huiF : UnifIntegrable F 2 μ := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := huiH hε
    refine ⟨δ, hδ, fun n s hs hμs => ?_⟩
    calc
      eLpNorm (s.indicator (F n)) 2 μ ≤ eLpNorm (s.indicator H) 2 μ := by
        refine eLpNorm_mono_ae_real ?_
        filter_upwards [hdom n] with x hx
        by_cases hxs : x ∈ s
        · simpa [Set.indicator_of_mem, hxs] using hx
        · simp [Set.indicator_of_notMem, hxs]
      _ ≤ ENNReal.ofReal ε := hδ' 0 s hs hμs
  have hutH : UnifTight (fun _ : ℕ => H) 2 μ := by
    exact MeasureTheory.unifTight_const (p := (2 : ENNReal)) (by simp) hH_memLp
  have hutF : UnifTight F 2 μ := by
    intro ε hε
    obtain ⟨s, hμs, hs'⟩ := hutH hε
    refine ⟨s, hμs, fun n => ?_⟩
    calc
      eLpNorm (sᶜ.indicator (F n)) 2 μ ≤ eLpNorm (sᶜ.indicator H) 2 μ := by
        refine eLpNorm_mono_ae_real ?_
        filter_upwards [hdom n] with x hx
        by_cases hxs : x ∈ sᶜ
        · simpa [Set.indicator_of_mem, hxs] using hx
        · simp [Set.indicator_of_notMem, hxs]
      _ ≤ ε := hs' 0
  have hLpF0 :
      Filter.Tendsto (fun n => eLpNorm (F n - fun _ => (0 : ℝ)) 2 μ)
        Filter.atTop (nhds 0) := by
    exact
      MeasureTheory.tendsto_Lp_of_tendsto_ae
        (μ := μ) (p := (2 : ENNReal)) (hp := by norm_num) (hp' := by simp)
        (haef := hF_meas) (hg' := MeasureTheory.MemLp.zero' (p := (2 : ENNReal)) (μ := μ))
        huiF hutF hF_ae
  exact hLpF0.congr' (Filter.Eventually.of_forall fun n => by
    congr 1
    funext x
    simp)
end DeGiorgi
