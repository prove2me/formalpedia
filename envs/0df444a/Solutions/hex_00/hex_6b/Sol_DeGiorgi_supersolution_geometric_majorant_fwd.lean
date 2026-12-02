-- Prove2me | solution 1 for DeGiorgi.supersolution_geometric_majorant_fwd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:21:45.806452+00:00
-- url     : https://prove2.me/submissions/207c81a4-6f10-4d0d-8dd7-d0b2fe5fdc96

import Definitions.hex_2e.hex_b6.Def_DeGiorgi_Supersolutions_ForwardIteration_OneStep
import Definitions.hex_bc.hex_83.Def_DeGiorgi_Supersolutions_ForwardIteration_Iteration
import Theorems.hex_2f.hex_91.Thm_DeGiorgi_superStepConstFwd_le
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_51.hex_a4.Thm_DeGiorgi_inv_moserExponentSeq
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos
import Theorems.hex_15.hex_41.Thm_DeGiorgi_moserDecayRatio_lt_one
import Theorems.hex_db.hex_5f.Thm_DeGiorgi_moserDecayRatio_nonneg
import Theorems.hex_4d.hex_f9.Thm_DeGiorgi_moserDecayRatio_sum_le_half_dim
import Theorems.hex_f6.hex_3e.Thm_DeGiorgi_moserDecayRatio_weighted_sum_le_tsum
import Theorems.hex_33.hex_1f.Thm_DeGiorgi_one_le_C_MoserAnchor
import Theorems.hex_d2.hex_c1.Thm_DeGiorgi_one_le_moserChi
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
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
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {q : ℝ} {m : ℕ}
    (hq : 0 < q) (hq1 : q < 1) :
    let p₀ := q * (moserChi d)⁻¹ ^ m
    ∏ i ∈ Finset.range (m + 1), superStepConstFwd (d := d) A p₀ i ≤
      (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1) ^
        ((d : ℝ) / 2)) ^ (1 / p₀) := by
  intro p₀
  have hp₀ : 0 < p₀ := by
    dsimp [p₀]
    exact mul_pos hq (pow_pos (inv_pos.mpr (moserChi_pos (d := d) hd)) m)
  let ρ := moserDecayRatio d
  let K₀ : ℝ := 16 * C_MoserAnchor d
  let L : ℝ := A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1
  let K : ℝ := K₀ * L
  let CC : ℝ := 4 * moserChi d ^ 2
  let S : ℝ := Finset.sum (Finset.range (m + 1)) (fun i => ρ ^ i)
  let T : ℝ := Finset.sum (Finset.range (m + 1)) (fun i => (i : ℝ) * ρ ^ i)
  have hρ_nonneg : 0 ≤ ρ := by
    simpa [ρ] using moserDecayRatio_nonneg (d := d) hd
  have hρ_lt_one : ρ < 1 := by
    simpa [ρ] using moserDecayRatio_lt_one (d := d) hd
  have hS_le : S ≤ (d : ℝ) / 2 := by
    simpa [ρ, S] using moserDecayRatio_sum_le_half_dim (d := d) hd (m + 1)
  have hT_le : T ≤ ∑' i : ℕ, (i : ℝ) * ρ ^ i := by
    simpa [ρ, T] using moserDecayRatio_weighted_sum_le_tsum (d := d) hd (m + 1)
  have hK₀_ge_one : 1 ≤ K₀ := by
    dsimp [K₀]
    nlinarith [one_le_C_MoserAnchor (d := d)]
  have hK₀_nonneg : 0 ≤ K₀ := by linarith
  have hL_ge_one : 1 ≤ L := by
    dsimp [L]
    have hterm_nonneg : 0 ≤ A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 := by
      exact div_nonneg (mul_nonneg A.1.Λ_nonneg (sq_nonneg p₀)) (sq_nonneg (1 - q))
    linarith
  have hL_nonneg : 0 ≤ L := by linarith
  have hK_pos : 0 < K := by
    dsimp [K]
    exact mul_pos (lt_of_lt_of_le zero_lt_one hK₀_ge_one) (by positivity)
  have hK_nonneg : 0 ≤ K := hK_pos.le
  have hCC_pos : 0 < CC := by
    dsimp [CC]
    exact mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos (moserChi_pos (d := d) hd))
  have hCC_nonneg : 0 ≤ CC := hCC_pos.le
  have hstep_le : ∀ i, i ∈ Finset.range (m + 1) →
      superStepConstFwd (d := d) A p₀ i ≤ (K * CC ^ i) ^
        (1 / moserExponentSeq d p₀ i) := by
    intro i hi
    simpa [p₀, K, K₀, L, CC] using superStepConstFwd_le (d := d) hd A hq hq1 hi
  have hstep_nonneg : ∀ i, i ∈ Finset.range (m + 1) →
      0 ≤ superStepConstFwd (d := d) A p₀ i := by
    intro i _
    dsimp [superStepConstFwd]
    apply Real.rpow_nonneg
    apply mul_nonneg
    · exact div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d)))
        (sq_nonneg _)
    · nlinarith [A.1.Λ_nonneg, sq_nonneg (moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i))]
  have hprod_le :
      ∏ i ∈ Finset.range (m + 1), superStepConstFwd (d := d) A p₀ i ≤
        ∏ i ∈ Finset.range (m + 1), (K * CC ^ i) ^
          (1 / moserExponentSeq d p₀ i) :=
    Finset.prod_le_prod hstep_nonneg hstep_le
  have hprod_eval :
      ∀ n : ℕ,
        ∏ i ∈ Finset.range n, (K * CC ^ i) ^
            (1 / moserExponentSeq d p₀ i) =
          (K ^ (Finset.sum (Finset.range n) (fun i => ρ ^ i)) *
            CC ^ (Finset.sum (Finset.range n) (fun i => (i : ℝ) * ρ ^ i))) ^
            (1 / p₀) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ihn =>
        let Sₙ : ℝ := Finset.sum (Finset.range n) (fun i => ρ ^ i)
        let Tₙ : ℝ := Finset.sum (Finset.range n) (fun i => (i : ℝ) * ρ ^ i)
        have hinv :
            1 / moserExponentSeq d p₀ n = ρ ^ n / p₀ := by
          simpa [ρ] using inv_moserExponentSeq (d := d) hd hp₀ n
        have hdiv_eq :
            1 / moserExponentSeq d p₀ n = ρ ^ n * (1 / p₀) := by
          rw [hinv]
          ring
        rw [Finset.prod_range_succ, ihn, hdiv_eq]
        have hKC_nonneg : 0 ≤ K * CC ^ n := by
          exact mul_nonneg hK_nonneg (pow_nonneg hCC_nonneg n)
        rw [Real.rpow_mul hKC_nonneg]
        rw [Real.mul_rpow hK_nonneg (pow_nonneg hCC_nonneg n)]
        have hCC_pow :
            ((CC ^ n : ℝ)) ^ (ρ ^ n) = CC ^ ((n : ℝ) * ρ ^ n) := by
          rw [show ((CC ^ n : ℝ)) = CC ^ (n : ℝ) by rw [Real.rpow_natCast]]
          rw [← Real.rpow_mul hCC_nonneg]
        rw [hCC_pow]
        have hfront_nonneg :
            0 ≤ K ^ (ρ ^ n) * CC ^ ((n : ℝ) * ρ ^ n) := by
          exact mul_nonneg (Real.rpow_nonneg hK_nonneg _) (Real.rpow_nonneg hCC_nonneg _)
        have hback_nonneg :
            0 ≤ K ^ Sₙ * CC ^ Tₙ := by
          exact mul_nonneg (Real.rpow_nonneg hK_nonneg _) (Real.rpow_nonneg hCC_nonneg _)
        rw [mul_comm, ← Real.mul_rpow hfront_nonneg hback_nonneg]
        congr 1
        calc
          (K ^ (ρ ^ n) * CC ^ ((n : ℝ) * ρ ^ n)) * (K ^ Sₙ * CC ^ Tₙ)
              = (K ^ (ρ ^ n) * K ^ Sₙ) * (CC ^ ((n : ℝ) * ρ ^ n) * CC ^ Tₙ) := by
                  ring
          _ = K ^ (ρ ^ n + Sₙ) * CC ^ (((n : ℝ) * ρ ^ n) + Tₙ) := by
                rw [← Real.rpow_add hK_pos, ← Real.rpow_add hCC_pos]
          _ =
              K ^ (Finset.sum (Finset.range (n + 1)) (fun i => ρ ^ i)) *
                CC ^ (Finset.sum (Finset.range (n + 1))
                  (fun i => (i : ℝ) * ρ ^ i)) := by
                simp [Sₙ, Tₙ, Finset.sum_range_succ, add_comm]
  have hK_pow_eq :
      K ^ S = K₀ ^ S * L ^ S := by
    rw [show K = K₀ * L by rfl, Real.mul_rpow hK₀_nonneg hL_nonneg]
  have hK₀_pow_le : K₀ ^ S ≤ K₀ ^ ((d : ℝ) / 2) := by
    exact Real.rpow_le_rpow_of_exponent_le hK₀_ge_one hS_le
  have hL_pow_le : L ^ S ≤ L ^ ((d : ℝ) / 2) := by
    exact Real.rpow_le_rpow_of_exponent_le hL_ge_one hS_le
  have hK_le :
      K ^ S ≤ K₀ ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2) := by
    rw [hK_pow_eq]
    exact mul_le_mul hK₀_pow_le hL_pow_le
      (Real.rpow_nonneg hL_nonneg _) (Real.rpow_nonneg hK₀_nonneg _)
  have h4_le :
      (4 : ℝ) ^ T ≤ 4 ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) := by
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hT_le
  have hchi_sq_ge_one : 1 ≤ moserChi d ^ 2 := by
    exact one_le_pow₀ (one_le_moserChi (d := d) hd)
  have hchi_le :
      (moserChi d ^ 2) ^ T ≤ (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) := by
    exact Real.rpow_le_rpow_of_exponent_le hchi_sq_ge_one hT_le
  have hCC_le :
      CC ^ T ≤
        4 ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) *
          (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) := by
    calc
      CC ^ T = (4 : ℝ) ^ T * (moserChi d ^ 2) ^ T := by
        rw [show CC = 4 * (moserChi d ^ 2) by simp [CC]]
        rw [Real.mul_rpow (by positivity) (sq_nonneg _)]
      _ ≤ 4 ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) *
            (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) := by
          exact mul_le_mul h4_le hchi_le
            (Real.rpow_nonneg (sq_nonneg _) _)
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
  have hK₀_pow_le_big :
      K₀ ^ ((d : ℝ) / 2) ≤ ((32 : ℝ) * C_MoserAnchor d) ^ ((d : ℝ) / 2) := by
    exact Real.rpow_le_rpow
      hK₀_nonneg
      (by
        dsimp [K₀]
        nlinarith [one_le_C_MoserAnchor (d := d)])
      (by positivity)
  have hCMoser_le :
      K₀ ^ ((d : ℝ) / 2) * 4 ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) ≤ C_Moser d := by
    have hbase :
        K₀ ^ ((d : ℝ) / 2) * 4 ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) ≤
          ((32 : ℝ) * C_MoserAnchor d) ^ ((d : ℝ) / 2) *
            4 ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) := by
      exact mul_le_mul_of_nonneg_right hK₀_pow_le_big
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
    have hmax :
        ((32 : ℝ) * C_MoserAnchor d) ^ ((d : ℝ) / 2) *
            4 ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) ≤
          C_Moser d := by
      dsimp [C_Moser, ρ]
      split_ifs with hlt
      · exact
          le_max_right (C_MoserAnchor d)
            (((32 : ℝ) * C_MoserAnchor d) ^ ((d : ℝ) / 2) *
              4 ^ (∑' i : ℕ, (i : ℝ) * moserDecayRatio d ^ i))
      · exact False.elim (hlt hd)
    exact hbase.trans hmax
  have hCweak_eq :
      C_Moser d * (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) =
        C_weakHarnack0 d := by
    simp [C_weakHarnack0, hd, ρ]
  have hbody_le :
      K ^ S * CC ^ T ≤
        C_weakHarnack0 d * L ^ ((d : ℝ) / 2) := by
    have hK_target_nonneg :
        0 ≤ K₀ ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2) := by
      exact mul_nonneg (Real.rpow_nonneg hK₀_nonneg _) (Real.rpow_nonneg hL_nonneg _)
    calc
      K ^ S * CC ^ T
          ≤ (K₀ ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2)) *
              (4 ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) *
                (moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i)) := by
            exact mul_le_mul hK_le hCC_le
              (Real.rpow_nonneg hCC_nonneg _)
              hK_target_nonneg
      _ = (K₀ ^ ((d : ℝ) / 2) * 4 ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i)) *
            ((moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) * L ^ ((d : ℝ) / 2)) := by
              ring
      _ ≤ C_Moser d *
            ((moserChi d ^ 2) ^ (∑' i : ℕ, (i : ℝ) * ρ ^ i) * L ^ ((d : ℝ) / 2)) := by
              exact mul_le_mul_of_nonneg_right hCMoser_le
                (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg hL_nonneg _))
      _ = C_weakHarnack0 d * L ^ ((d : ℝ) / 2) := by
            rw [← hCweak_eq]
            ring
  calc
    ∏ i ∈ Finset.range (m + 1), superStepConstFwd (d := d) A p₀ i
        ≤ ∏ i ∈ Finset.range (m + 1), (K * CC ^ i) ^ (1 / moserExponentSeq d p₀ i) := hprod_le
    _ = (K ^ S * CC ^ T) ^ (1 / p₀) := by
          simpa [ρ, S, T] using hprod_eval (m + 1)
    _ ≤ (C_weakHarnack0 d * L ^ ((d : ℝ) / 2)) ^ (1 / p₀) := by
          exact Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg hK_nonneg _) (Real.rpow_nonneg hCC_nonneg _))
            hbody_le (by positivity)
    _ = (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1) ^ ((d : ℝ) / 2)) ^ (1 / p₀) := by
          simp [L]
end DeGiorgi
