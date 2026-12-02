-- Prove2me | solution 1 for DeGiorgi.dyadicBallAverageLimit_holder_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:32:28.749575+00:00
-- url     : https://prove2.me/submissions/db363249-1f3d-48f7-8a6f-70b582a6f763

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_c0.hex_be.Thm_DeGiorgi_HasCampanatoBound_nonneg
import Theorems.hex_fd.hex_a2.Thm_DeGiorgi_ball_subset_ball_of_mem_ball_half
import Theorems.hex_8e.hex_b8.Thm_DeGiorgi_ballAverage_sub_ballAverage_sameRadius_le_campanato
import Theorems.hex_38.hex_f1.Thm_DeGiorgi_dyadicBallAverage_tail_le

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp)
    {x y : E}
    (hx : x ∈ Metric.ball x₀ (R / 2))
    (hy : y ∈ Metric.ball x₀ (R / 2))
    (hsmall : ‖x - y‖ ≤ R / 2) :
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
      ≤ C_campanato_holder d α * C_camp * ‖x - y‖ ^ α := by
  let outer : Set E := Metric.ball x₀ R
  let ρ : ℝ := R / 2
  let q : ℝ := (2 : ℝ) ^ (-α)
  let invDen : ℝ := (1 - q)⁻¹
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρR : ρ ≤ R := by
    dsimp [ρ]
    linarith
  have hC_nonneg : 0 ≤ C_camp := hcamp.nonneg hα hR
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    have h2a : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    exact inv_lt_one_of_one_lt₀ h2a
  have hden_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have h2a_le : (2 : ℝ) ^ α ≤ 2 := by
    simpa using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hα_le)
  have hq_ge_half : (1 / 2 : ℝ) ≤ q := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    have h2a_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    simpa [one_div] using (one_div_le_one_div_of_le h2a_pos h2a_le)
  have hinvDen_ge_two : (2 : ℝ) ≤ invDen := by
    dsimp [invDen]
    have hden_half : 1 - q ≤ (1 / 2 : ℝ) := by linarith
    have hinv := one_div_le_one_div_of_le hden_pos hden_half
    simpa using hinv
  have hsubx : Metric.ball x ρ ⊆ outer :=
    ball_subset_ball_of_mem_ball_half hx hρ.le le_rfl
  have hsuby : Metric.ball y ρ ⊆ outer :=
    ball_subset_ball_of_mem_ball_half hy hρ.le le_rfl
  let K1 : ℝ := (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α
  have hK1_nonneg : 0 ≤ K1 := by
    dsimp [K1]
    positivity
  by_cases hxy_eq : x = y
  · subst x
    have hzero : ‖y - y‖ ^ α = 0 := by
      simp [Real.zero_rpow hα.ne']
    rw [sub_self, abs_zero, hzero]
    simp
  · have hdist_pos : 0 < ‖x - y‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy_eq)
    obtain ⟨n, hn_lt, hn_le⟩ := exists_nat_pow_near_of_lt_one
      (show 0 < ‖x - y‖ / ρ by exact div_pos hdist_pos hρ)
      (show ‖x - y‖ / ρ ≤ 1 by
        have hsmall' : ‖x - y‖ ≤ 1 * ρ := by simpa [ρ] using hsmall
        exact (div_le_iff₀ hρ).2 hsmall')
      (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)
    let r_n : ℝ := ρ / (2 : ℝ) ^ n
    let ax : ℝ := dyadicBallAverage u x ρ n
    let ay : ℝ := dyadicBallAverage u y ρ n
    let lx : ℝ := dyadicBallAverageLimit u x ρ
    let ly : ℝ := dyadicBallAverageLimit u y ρ
    have hrn : 0 < r_n := by
      dsimp [r_n]
      positivity
    have hrn_half : r_n ≤ R / 2 := by
      calc
        r_n ≤ ρ := by
          dsimp [r_n]
          exact div_le_self hρ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        _ = R / 2 := by rfl
    have hrnR : r_n ≤ R := le_trans hrn_half hρR
    have hsubx_n : Metric.ball x r_n ⊆ outer :=
      ball_subset_ball_of_mem_ball_half hx hrn.le hrn_half
    have hsuby_n : Metric.ball y r_n ⊆ outer :=
      ball_subset_ball_of_mem_ball_half hy hrn.le hrn_half
    have hdist_le_rn_norm : ‖x - y‖ ≤ r_n := by
      have h := (div_le_iff₀ hρ).1 hn_le
      simpa [r_n, div_eq_mul_inv, inv_pow, mul_assoc, mul_left_comm, mul_comm] using h
    have hdist_le_rn : dist x y ≤ r_n := by
      simpa [dist_eq_norm] using hdist_le_rn_norm
    have hrn_lt_two_norm : r_n < 2 * ‖x - y‖ := by
      have h := (lt_div_iff₀ hρ).mp hn_lt
      calc
        r_n = ρ * ((1 / 2 : ℝ) ^ n) := by
          dsimp [r_n]
          rw [div_eq_mul_inv]
          have hpowinv : ((2 : ℝ) ^ n)⁻¹ = ((1 / 2 : ℝ) ^ n) := by
            rw [one_div]
            exact (inv_pow (2 : ℝ) n).symm
          exact congrArg (fun t : ℝ => ρ * t) hpowinv
        _ = 2 * (ρ * ((1 / 2 : ℝ) ^ (n + 1))) := by
          rw [pow_succ]
          ring
        _ < 2 * ‖x - y‖ := by
          have h' : ρ * ((1 / 2 : ℝ) ^ (n + 1)) < ‖x - y‖ := by
            simpa [mul_comm] using h
          gcongr
    have hrpow_le_two :
        r_n ^ α ≤ 2 * ‖x - y‖ ^ α := by
      calc
        r_n ^ α ≤ (2 * ‖x - y‖) ^ α := by
          exact Real.rpow_le_rpow (by positivity) hrn_lt_two_norm.le hα.le
        _ = (2 : ℝ) ^ α * ‖x - y‖ ^ α := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
        _ ≤ 2 * ‖x - y‖ ^ α := by
            exact mul_le_mul_of_nonneg_right h2a_le
              (Real.rpow_nonneg (norm_nonneg _) _)
    have hrpow_eq : r_n ^ α = ρ ^ α * q ^ n := by
      dsimp [r_n, q]
      calc
        (ρ / (2 : ℝ) ^ n) ^ α = ρ ^ α / (((2 : ℝ) ^ n) ^ α) := by
          rw [Real.div_rpow hρ.le (by positivity)]
        _ = ρ ^ α / (((2 : ℝ) ^ α) ^ n) := by
          rw [← Real.rpow_natCast_mul (by positivity) n α]
          rw [mul_comm, Real.rpow_mul_natCast (by positivity)]
        _ = ρ ^ α * ((((2 : ℝ) ^ α) ^ n)⁻¹) := by rw [div_eq_mul_inv]
        _ = ρ ^ α * (((2 : ℝ) ^ α)⁻¹) ^ n := by rw [inv_pow]
        _ = ρ ^ α * ((2 : ℝ) ^ (-α)) ^ n := by
            rw [Real.rpow_neg (by positivity)]
    have hscaleTail :
        (2 : ℝ) ^ d * invDen * C_camp * r_n ^ α ≤ K1 := by
      dsimp [K1]
      calc
        (2 : ℝ) ^ d * invDen * C_camp * r_n ^ α
            ≤ (2 : ℝ) ^ d * invDen * C_camp * (2 * ‖x - y‖ ^ α) := by
                gcongr
        _ = (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α := by
            rw [pow_succ']
            ring
    have htailx :
        dist ax lx ≤ (2 : ℝ) ^ d * invDen * C_camp * r_n ^ α := by
      simpa [ax, lx, invDen, q, hrpow_eq, div_eq_mul_inv,
        mul_assoc, mul_left_comm, mul_comm] using
        (dyadicBallAverage_tail_le hα hcamp hρ hρR hsubx n)
    have htaily :
        dist ay ly ≤ (2 : ℝ) ^ d * invDen * C_camp * r_n ^ α := by
      simpa [ay, ly, invDen, q, hrpow_eq, div_eq_mul_inv,
        mul_assoc, mul_left_comm, mul_comm] using
        (dyadicBallAverage_tail_le hα hcamp hρ hρR hsuby n)
    have htailxK : dist ax lx ≤ K1 := by
      exact htailx.trans hscaleTail
    have htailyK : dist ay ly ≤ K1 := by
      exact htaily.trans hscaleTail
    have havgxy :
        |ax - ay| ≤ (2 : ℝ) ^ (d + 1) * C_camp * r_n ^ α := by
      simpa [ax, ay, dyadicBallAverage, r_n] using
        (ballAverage_sub_ballAverage_sameRadius_le_campanato
          hcamp hrn hrnR hdist_le_rn hsubx_n hsuby_n)
    have hscaleAvg :
        (2 : ℝ) ^ (d + 1) * C_camp * r_n ^ α ≤ K1 := by
      dsimp [K1]
      calc
        (2 : ℝ) ^ (d + 1) * C_camp * r_n ^ α
            ≤ (2 : ℝ) ^ (d + 1) * C_camp * (2 * ‖x - y‖ ^ α) := by
                gcongr
        _ ≤ (2 : ℝ) ^ (d + 1) * C_camp * (invDen * ‖x - y‖ ^ α) := by
                gcongr
        _ = (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α := by
                ring
    have havgxyK : |ax - ay| ≤ K1 := by
      exact havgxy.trans hscaleAvg
    have htri : dist lx ly ≤ dist lx ax + dist ax ay + dist ay ly := by
      calc
        dist lx ly ≤ dist lx ax + dist ax ly := dist_triangle _ _ _
        _ ≤ dist lx ax + (dist ax ay + dist ay ly) := by
            gcongr
            exact dist_triangle _ _ _
        _ = dist lx ax + dist ax ay + dist ay ly := by ring
    have hlxax : dist lx ax ≤ K1 := by
      simpa [dist_comm] using htailxK
    have haxay : dist ax ay ≤ K1 := by
      simpa [Real.dist_eq] using havgxyK
    have hsumK : dist lx ax + dist ax ay + dist ay ly ≤ K1 + K1 + K1 := by
      exact add_le_add (add_le_add hlxax haxay) htailyK
    calc
      |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
          = |lx - ly| := by simp [lx, ly, ρ]
      _ ≤ K1 + K1 + K1 := by
          calc
            |lx - ly| = dist lx ly := by rw [Real.dist_eq]
            _ ≤ dist lx ax + dist ax ay + dist ay ly := htri
            _ ≤ K1 + K1 + K1 := hsumK
      _ ≤ 4 * K1 := by
          linarith
      _ = C_campanato_holder d α * C_camp * ‖x - y‖ ^ α := by
          dsimp [K1, C_campanato_holder, invDen, q]
          ring
end DeGiorgi
