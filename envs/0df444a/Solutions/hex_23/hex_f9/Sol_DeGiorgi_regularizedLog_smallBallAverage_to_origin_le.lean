-- Prove2me | solution 1 for DeGiorgi.regularizedLog_smallBallAverage_to_origin_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:40:52.626276+00:00
-- url     : https://prove2.me/submissions/5dcdc20f-b27a-408e-80b9-c6397c500e90

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_7d.hex_e9.Thm_DeGiorgi_crossover_bmo_scale_nonneg
import Theorems.hex_ff.hex_c7.Thm_DeGiorgi_regularizedLog_smallBallAverage_step_le_measurable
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
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε)
    {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ)) :
    let v := regularizedLogMeasurable (A := A) hu_pos hsuper hε
    |⨍ z in Metric.ball x (1 / 48 : ℝ), v z ∂volume -
        ⨍ z in Metric.ball (0 : E) (1 / 48 : ℝ), v z ∂volume|
      ≤ 24 * (2 : ℝ) ^ (d + 1) *
          (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) := by
  intro v
  let L : ℝ := (2 : ℝ) ^ (d + 1) * (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2))
  let xk : ℕ → E := fun k => (((k : ℝ) / 24 : ℝ)) • x
  let avgAt : E → ℝ := fun c => ⨍ z in Metric.ball c (1 / 48 : ℝ), v z ∂volume
  have hΛ_nonneg : 0 ≤ A.1.Λ := by
    have hΛge : 1 ≤ A.1.Λ := by
      have hΛ := A.1.hΛ
      rw [A.2] at hΛ
      simpa using hΛ
    linarith
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    refine mul_nonneg ?_ ?_
    · positivity
    · refine mul_nonneg crossover_bmo_scale_nonneg ?_
      exact Real.rpow_nonneg hΛ_nonneg _
  have hx_norm : ‖x‖ ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hxk_mem : ∀ k, k ≤ 24 → xk k ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ) := by
    intro k hk
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖xk k - 0‖ = ‖xk k‖ := by simp
      _ = ‖((k : ℝ) / 24 : ℝ)‖ * ‖x‖ := by
        simp [xk, norm_smul]
      _ = ((k : ℝ) / 24) * ‖x‖ := by
        have hk_nonneg : 0 ≤ (k : ℝ) / 24 := by positivity
        rw [Real.norm_of_nonneg hk_nonneg]
      _ ≤ ((k : ℝ) / 24) * (1 / 2 : ℝ) := by
        gcongr
      _ ≤ 1 / 2 := by
        have hk' : (k : ℝ) ≤ 24 := by exact_mod_cast hk
        nlinarith
  have hstep : ∀ k, k < 24 → |avgAt (xk (k + 1)) - avgAt (xk k)| ≤ L := by
    intro k hk
    have hk_mem : xk k ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ) :=
      hxk_mem k (Nat.le_of_lt hk)
    have hk1_mem : xk (k + 1) ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ) :=
      hxk_mem (k + 1) (Nat.succ_le_of_lt hk)
    have hdist : dist (xk k) (xk (k + 1)) ≤ (1 / 48 : ℝ) := by
      have hdiff :
          xk (k + 1) - xk k =
            ((((k + 1 : ℕ) : ℝ) / 24 - (k : ℝ) / 24 : ℝ) • x) := by
        simpa [xk] using
          (sub_smul ((((k + 1 : ℕ) : ℝ) / 24 : ℝ)) (((k : ℝ) / 24 : ℝ)) x).symm
      have hk_cast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by
        norm_num
      have hscalar :
          (((k + 1 : ℕ) : ℝ) / 24 - (k : ℝ) / 24 : ℝ) = (1 / 24 : ℝ) := by
        rw [hk_cast]
        ring
      calc
        dist (xk k) (xk (k + 1)) = ‖xk (k + 1) - xk k‖ := by
          rw [dist_eq_norm, norm_sub_rev]
        _ = ‖((((k + 1 : ℕ) : ℝ) / 24 - (k : ℝ) / 24 : ℝ) • x)‖ := by
            rw [hdiff]
        _ = ‖(1 / 24 : ℝ) • x‖ := by
            rw [hscalar]
        _ = (1 / 24 : ℝ) * ‖x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ (1 / 24 : ℝ) * (1 / 2 : ℝ) := by
            gcongr
        _ = (1 / 48 : ℝ) := by
            ring
    have hstep0 :=
      regularizedLog_smallBallAverage_step_le_measurable (d := d) (A := A)
        hu_pos hsuper hε hk_mem hk1_mem hdist
    simpa [abs_sub_comm, avgAt, L] using hstep0
  have hind : ∀ k, k ≤ 24 → |avgAt (xk k) - avgAt (xk 0)| ≤ (k : ℝ) * L := by
    intro k hk
    induction k with
    | zero =>
        simp [avgAt, xk, L]
    | succ k ih =>
        have hklt : k < 24 := Nat.lt_of_succ_le hk
        have hk_le : k ≤ 24 := Nat.le_of_lt hklt
        have htri :
            |avgAt (xk (k + 1)) - avgAt (xk 0)| ≤
              |avgAt (xk (k + 1)) - avgAt (xk k)| + |avgAt (xk k) - avgAt (xk 0)| := by
          have hsplit :
              avgAt (xk (k + 1)) - avgAt (xk 0) =
                (avgAt (xk (k + 1)) - avgAt (xk k)) +
                  (avgAt (xk k) - avgAt (xk 0)) := by
            ring
          rw [hsplit]
          exact abs_add_le _ _
        calc
          |avgAt (xk (k + 1)) - avgAt (xk 0)|
              ≤ |avgAt (xk (k + 1)) - avgAt (xk k)| +
                  |avgAt (xk k) - avgAt (xk 0)| := htri
          _ ≤ L + (k : ℝ) * L := by
                gcongr
                · exact hstep k hklt
                · exact ih hk_le
          _ = ((k + 1 : ℕ) : ℝ) * L := by
                have hk_cast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by
                  norm_num
                rw [hk_cast]
                ring
  have h24 := hind 24 le_rfl
  have hx24 : xk 24 = x := by
    simp [xk]
  have hx0 : xk 0 = (0 : E) := by
    simp [xk]
  rw [hx24, hx0] at h24
  convert h24 using 1
  ring
end DeGiorgi
