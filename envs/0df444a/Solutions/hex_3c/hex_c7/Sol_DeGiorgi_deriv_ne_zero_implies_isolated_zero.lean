-- Prove2me | solution 1 for DeGiorgi.deriv_ne_zero_implies_isolated_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:56:35.22517+00:00
-- url     : https://prove2.me/submissions/4336d9bb-0254-4d97-9734-9f4bd79618a8

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution {f : ℝ → ℝ} {x : ℝ} {c : ℝ}
    (hf : HasDerivAt f c x) (hfx : f x = 0) (hc : c ≠ 0) :
    ∃ δ > 0, ∀ h, 0 < |h| → |h| < δ → f (x + h) ≠ 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  rw [Asymptotics.isLittleO_iff] at hf
  have hfilt := hf (half_pos hc_pos)
  rw [Filter.eventually_iff_exists_mem] at hfilt
  obtain ⟨S, hS_mem, hS⟩ := hfilt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hS_mem
  refine ⟨δ, hδ_pos, fun h hh_pos hh_lt hf_eq => ?_⟩
  have hh_in : h ∈ S := hδ_sub (by simp; exact hh_lt)
  have h1 := hS h hh_in
  simp only [hfx, sub_zero, Real.norm_eq_abs, smul_eq_mul] at h1
  rw [hf_eq, zero_sub, abs_neg, abs_mul] at h1
  nlinarith
end DeGiorgi
