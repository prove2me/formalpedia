-- Prove2me | solution 1 for DeGiorgi.superStepConstFwd_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:20:39.343398+00:00
-- url     : https://prove2.me/submissions/ee1b2477-2307-45f4-a49c-9ff2538b2412

import Definitions.hex_2e.hex_b6.Def_DeGiorgi_Supersolutions_ForwardIteration_OneStep
import Definitions.hex_bc.hex_83.Def_DeGiorgi_Supersolutions_ForwardIteration_Iteration
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos
import Theorems.hex_3c.hex_43.Thm_DeGiorgi_moserExponentSeq_pos
import Theorems.hex_33.hex_d1.Thm_DeGiorgi_moserRadius_gap
import Theorems.hex_33.hex_1f.Thm_DeGiorgi_one_le_C_MoserAnchor
import Theorems.hex_5a.hex_97.Thm_DeGiorgi_one_lt_moserChi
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
    {q : ℝ} {m i : ℕ}
    (hq : 0 < q) (hq1 : q < 1)
    (hi : i ∈ Finset.range (m + 1)) :
    let p₀ := q * (moserChi d)⁻¹ ^ m
    superStepConstFwd (d := d) A p₀ i ≤
      (16 * C_MoserAnchor d * (A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1) *
        (4 * moserChi d ^ 2) ^ i) ^
        (1 / moserExponentSeq d p₀ i) := by
  intro p₀
  have hp₀ : 0 < p₀ := by
    dsimp [p₀]
    exact mul_pos hq (pow_pos (inv_pos.mpr (moserChi_pos (d := d) hd)) m)
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  unfold superStepConstFwd
  apply Real.rpow_le_rpow
  · apply mul_nonneg
    · exact div_nonneg
        (le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d)))
        (sq_nonneg _)
    · nlinarith [A.1.Λ_nonneg, sq_nonneg (moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i))]
  · have hp_i : 0 < moserExponentSeq d p₀ i := moserExponentSeq_pos (d := d) hd hp₀ i
    have hp_i_le_q : moserExponentSeq d p₀ i ≤ q := by
      dsimp [p₀]
      rw [moserExponentSeq, show q * (moserChi d)⁻¹ ^ m * moserChi d ^ i =
        q * ((moserChi d)⁻¹ ^ m * moserChi d ^ i) from by ring]
      have hprod_le : (moserChi d)⁻¹ ^ m * moserChi d ^ i ≤ 1 := by
        rw [inv_pow]
        have hchi_ge_one := (one_lt_moserChi (d := d) hd).le
        have hchi_pow_pos : (0 : ℝ) < moserChi d ^ m := pow_pos (moserChi_pos (d := d) hd) m
        rw [show (moserChi d ^ m)⁻¹ * moserChi d ^ i =
          moserChi d ^ i / moserChi d ^ m from by rw [div_eq_mul_inv, mul_comm]]
        rw [div_le_one hchi_pow_pos]
        exact pow_le_pow_right₀ hchi_ge_one hi_le
      calc q * ((moserChi d)⁻¹ ^ m * moserChi d ^ i) ≤ q * 1 :=
            mul_le_mul_of_nonneg_left hprod_le hq.le
        _ = q := mul_one q
    have hp_i_lt_one : moserExponentSeq d p₀ i < 1 := lt_of_le_of_lt hp_i_le_q hq1
    have hgap_eq : C_MoserAnchor d / (moserRadius i - moserRadius (i + 1)) ^ 2 =
        C_MoserAnchor d * (4 : ℝ) ^ (i + 2) := by
      rw [moserRadius_gap]
      have hsq : (((1 / 2 : ℝ) ^ (i + 2)) ^ 2) = (1 / 4 : ℝ) ^ (i + 2) := by
        rw [← pow_mul, show (i + 2) * 2 = 2 * (i + 2) by ring, pow_mul]; norm_num
      rw [hsq, div_eq_mul_inv,
        show (((1 / 4 : ℝ) ^ (i + 2))⁻¹) = (4 : ℝ) ^ (i + 2) by
          rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow]; norm_num]
    have hpow4 : (4 : ℝ) ^ (i + 2) = 16 * 4 ^ i := by
      rw [pow_add]
      ring
    have hratio_le :
        (moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i)) ^ 2 ≤
          (moserExponentSeq d p₀ i / (1 - q)) ^ 2 := by
      have hratio :
          moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i) ≤
            moserExponentSeq d p₀ i / (1 - q) := by
        have hden_pos : 0 < 1 - moserExponentSeq d p₀ i := by linarith
        have hqden_pos : 0 < 1 - q := by linarith
        field_simp [hden_pos.ne', hqden_pos.ne']
        nlinarith [hp_i_le_q]
      have hratio_nonneg : 0 ≤ moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i) :=
        div_nonneg hp_i.le (by linarith)
      have hratio_rhs_nonneg : 0 ≤ moserExponentSeq d p₀ i / (1 - q) :=
        div_nonneg hp_i.le (by linarith)
      nlinarith [sq_nonneg
        (moserExponentSeq d p₀ i / (1 - q) -
          moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i))]
    have hseq_sq : (moserExponentSeq d p₀ i) ^ 2 = p₀ ^ 2 * (moserChi d) ^ (2 * i) := by
      rw [moserExponentSeq]
      ring
    have hcoeff_le :
        A.1.Λ * (moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i)) ^ 2 + 1 ≤
          (A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1) * (moserChi d ^ 2) ^ i := by
      have hchi_sq_ge_one : 1 ≤ (moserChi d ^ 2) ^ i :=
        one_le_pow₀ (by nlinarith [one_lt_moserChi (d := d) hd])
      have hΛratio :
          A.1.Λ * (moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i)) ^ 2 ≤
            A.1.Λ * (p₀ ^ 2 / (1 - q) ^ 2) * (moserChi d ^ 2) ^ i := by
        calc A.1.Λ * (moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i)) ^ 2
            ≤ A.1.Λ * (moserExponentSeq d p₀ i / (1 - q)) ^ 2 :=
              mul_le_mul_of_nonneg_left hratio_le A.1.Λ_nonneg
          _ = A.1.Λ * ((moserExponentSeq d p₀ i) ^ 2 / (1 - q) ^ 2) := by
                field_simp [show (1 - q : ℝ) ≠ 0 by linarith]
          _ = A.1.Λ * (p₀ ^ 2 * (moserChi d) ^ (2 * i) / (1 - q) ^ 2) := by rw [hseq_sq]
          _ = A.1.Λ * (p₀ ^ 2 / (1 - q) ^ 2) * (moserChi d ^ 2) ^ i := by
                rw [pow_mul]
                field_simp [show (1 - q : ℝ) ≠ 0 by linarith]
      calc
        A.1.Λ * (moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i)) ^ 2 + 1
            ≤ A.1.Λ * (p₀ ^ 2 / (1 - q) ^ 2) * (moserChi d ^ 2) ^ i +
                (moserChi d ^ 2) ^ i := by
                  nlinarith
        _ = (A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1) * (moserChi d ^ 2) ^ i := by
              ring
    rw [hgap_eq, hpow4]
    calc C_MoserAnchor d * (16 * 4 ^ i) *
            (A.1.Λ * (moserExponentSeq d p₀ i / (1 - moserExponentSeq d p₀ i)) ^ 2 + 1)
        ≤ C_MoserAnchor d * (16 * 4 ^ i) *
            ((A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1) * (moserChi d ^ 2) ^ i) := by
          gcongr
          exact mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d)))
            (by positivity)
      _ = 16 * C_MoserAnchor d * (A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1) *
            (4 * moserChi d ^ 2) ^ i := by
          rw [show (4 * moserChi d ^ 2) ^ i = 4 ^ i * (moserChi d ^ 2) ^ i by rw [mul_pow]]
          ring
  · exact div_nonneg (by norm_num) (moserExponentSeq_pos (d := d) hd hp₀ i).le
end DeGiorgi
