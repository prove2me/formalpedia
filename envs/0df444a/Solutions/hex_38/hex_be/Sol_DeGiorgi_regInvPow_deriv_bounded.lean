-- Prove2me | solution 1 for DeGiorgi.regInvPow_deriv_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:17:12.838313+00:00
-- url     : https://prove2.me/submissions/1ddb0583-96a3-4f86-9ba4-8576ad12d067

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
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
namespace DeGiorgi
theorem _root_.solution {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ M : ℝ, ∀ t, |deriv (regInvPow ε p) t| ≤ M := by
  refine ⟨(p / 2) * ε ^ (-(p / 2) - 1), fun t => ?_⟩
  -- Compute HasDerivAt for f(t) = (√(t²+ε²))^{-(p/2)} - ε^{-(p/2)}
  have hpos : 0 < t ^ 2 + ε ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hsqrt_ne : Real.sqrt (t ^ 2 + ε ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
  -- d/dt[t² + ε²] = 2t
  have hd_sum : HasDerivAt (fun t => t ^ 2 + ε ^ 2) (2 * t) t := by
    simpa [pow_one] using (hasDerivAt_pow 2 t).add_const (ε ^ 2)
  -- d/dt[√(t²+ε²)] = t/√(t²+ε²)
  have hd_sqrt : HasDerivAt (fun t => Real.sqrt (t ^ 2 + ε ^ 2))
      (t / Real.sqrt (t ^ 2 + ε ^ 2)) t := by
    have := hd_sum.sqrt (ne_of_gt hpos)
    convert this using 1; field_simp
  -- d/dt[(√(t²+ε²))^α] = α · (√(t²+ε²))^{α-1} · t/√(t²+ε²)
  let α : ℝ := -(p / 2)
  have hd_rpow : HasDerivAt (fun t => (Real.sqrt (t ^ 2 + ε ^ 2)) ^ α)
      (α * (Real.sqrt (t ^ 2 + ε ^ 2)) ^ (α - 1) *
        (t / Real.sqrt (t ^ 2 + ε ^ 2))) t := by
    have h := hd_sqrt.rpow_const (p := α) (Or.inl hsqrt_ne)
    convert h using 1; ring
  -- d/dt[regInvPow ε p t] = α · (√(t²+ε²))^{α-1} · t/√(t²+ε²)
  have hd_f : HasDerivAt (regInvPow ε p)
      (α * (Real.sqrt (t ^ 2 + ε ^ 2)) ^ (α - 1) *
        (t / Real.sqrt (t ^ 2 + ε ^ 2))) t := by
    have := hd_rpow.sub (hasDerivAt_const t (ε ^ α))
    simp only [sub_zero] at this
    exact this
  rw [hd_f.deriv]
  -- Now bound: |α · (√(t²+ε²))^{α-1} · t/√(t²+ε²)|
  -- = (p/2) · |t/√(t²+ε²)| · (√(t²+ε²))^{-(p/2)-1}
  -- ≤ (p/2) · 1 · ε^{-(p/2)-1}
  have habs_ratio : |t / Real.sqrt (t ^ 2 + ε ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hsqrt_pos.le]
    exact (div_le_one hsqrt_pos).mpr (Real.abs_le_sqrt (by linarith [sq_nonneg ε]))
  have hsqrt_ge_eps : ε ≤ Real.sqrt (t ^ 2 + ε ^ 2) := by
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  have hrpow_bound : (Real.sqrt (t ^ 2 + ε ^ 2)) ^ (α - 1) ≤ ε ^ (α - 1) := by
    exact Real.rpow_le_rpow_of_nonpos hε hsqrt_ge_eps (by dsimp [α]; linarith)
  -- |α| = p/2
  have hα_abs : |α| = p / 2 := by dsimp [α]; rw [abs_neg]; exact abs_of_pos (by linarith)
  calc |α * (Real.sqrt (t ^ 2 + ε ^ 2)) ^ (α - 1) *
          (t / Real.sqrt (t ^ 2 + ε ^ 2))|
      = |α| * |(Real.sqrt (t ^ 2 + ε ^ 2)) ^ (α - 1)| *
          |t / Real.sqrt (t ^ 2 + ε ^ 2)| := by
        rw [abs_mul, abs_mul]
    _ ≤ (p / 2) * (Real.sqrt (t ^ 2 + ε ^ 2)) ^ (α - 1) *  1 := by
        rw [hα_abs, abs_of_nonneg (Real.rpow_nonneg hsqrt_pos.le _)]
        exact mul_le_mul_of_nonneg_left habs_ratio
          (mul_nonneg (by linarith) (Real.rpow_nonneg hsqrt_pos.le _))
    _ = (p / 2) * (Real.sqrt (t ^ 2 + ε ^ 2)) ^ (α - 1) := by ring
    _ ≤ (p / 2) * ε ^ (α - 1) := by
        exact mul_le_mul_of_nonneg_left hrpow_bound (by linarith)
    _ = (p / 2) * ε ^ (-(p / 2) - 1) := by dsimp [α]
end DeGiorgi
