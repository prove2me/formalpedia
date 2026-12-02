-- Prove2me | solution 1 for DeGiorgi.supersolution_iteration_forward
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:23:59.402491+00:00
-- url     : https://prove2.me/submissions/4f295c78-65fe-4955-ab81-eebd8f5a18bc

import Definitions.hex_2e.hex_b6.Def_DeGiorgi_Supersolutions_ForwardIteration_OneStep
import Definitions.hex_bc.hex_83.Def_DeGiorgi_Supersolutions_ForwardIteration_Iteration
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos
import Theorems.hex_3c.hex_43.Thm_DeGiorgi_moserExponentSeq_pos
import Theorems.hex_7b.hex_82.Thm_DeGiorgi_moserExponentSeq_succ
import Theorems.hex_84.hex_2a.Thm_DeGiorgi_moserExponentSeq_zero
import Theorems.hex_71.hex_e0.Thm_DeGiorgi_moserRadius_le_one
import Theorems.hex_88.hex_d7.Thm_DeGiorgi_moserRadius_pos
import Theorems.hex_ce.hex_b1.Thm_DeGiorgi_moserRadius_succ_lt
import Theorems.hex_39.hex_08.Thm_DeGiorgi_moserRadius_zero
import Theorems.hex_33.hex_1f.Thm_DeGiorgi_one_le_C_MoserAnchor
import Theorems.hex_5a.hex_97.Thm_DeGiorgi_one_lt_moserChi
import Theorems.hex_9c.hex_03.Thm_DeGiorgi_supersolution_preMoser_forward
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
    {u : E → ℝ} {q : ℝ} {m : ℕ}
    (hq : 0 < q) (hq1 : q < 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    let p₀ := q * (moserChi d)⁻¹ ^ m
    ∀ (_hpInt :
        IntegrableOn (fun x => |u x| ^ p₀)
          (Metric.ball (0 : E) 1) volume),
    ∀ n : ℕ, n ≤ m + 1 →
      IntegrableOn (fun x => |u x| ^ moserExponentSeq d p₀ n)
          (Metric.ball (0 : E) (moserRadius n)) volume ∧
        superIterNormFwd (d := d) (u := u) p₀ n ≤
          (∏ i ∈ Finset.range n, superStepConstFwd (d := d) A p₀ i) *
            superIterNormFwd (d := d) (u := u) p₀ 0 := by
  intro p₀ hpInt n hn
  -- p₀ = q · χ⁻ᵐ > 0
  have hp₀ : 0 < p₀ := mul_pos hq (pow_pos (inv_pos.mpr (moserChi_pos hd)) m)
  -- Key: moserExponentSeq d p₀ n = q · χ^{n-m}, so for n ≤ m, p_n ≤ q < 1
  induction n with
  | zero =>
    constructor
    · rwa [moserExponentSeq_zero, moserRadius_zero]
    · simp
  | succ n ihn =>
    have hn' : n ≤ m + 1 := Nat.le_of_succ_le hn
    obtain ⟨hInt_n, hbound_n⟩ := ihn hn'
    let p_n := moserExponentSeq d p₀ n
    have hp_n : 0 < p_n := moserExponentSeq_pos hd hp₀ n
    -- Need p_n < 1 for supersolution_preMoser_forward
    -- p_n = p₀ · χⁿ = q · χ^{n-m}. For n ≤ m: p_n ≤ q < 1.
    have hp_n_lt_one : p_n < 1 := by
      -- p_n = q * χ⁻ᵐ * χⁿ = q * χ^{n-m} ≤ q * χ⁰ = q < 1 when n ≤ m
      dsimp [p_n, p₀]
      rw [moserExponentSeq, show q * (moserChi d)⁻¹ ^ m * moserChi d ^ n =
        q * ((moserChi d)⁻¹ ^ m * moserChi d ^ n) from by ring]
      have hchi_pos := moserChi_pos hd
      have : n ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_of_succ_le_succ hn)) le_rfl)
      have hprod_le : (moserChi d)⁻¹ ^ m * moserChi d ^ n ≤ 1 := by
        rw [inv_pow]
        have hchi_ge_one := (one_lt_moserChi hd).le
        have hchi_pow_pos : (0 : ℝ) < moserChi d ^ m := pow_pos (moserChi_pos hd) m
        rw [show (moserChi d ^ m)⁻¹ * moserChi d ^ n =
          moserChi d ^ n / moserChi d ^ m from by rw [div_eq_mul_inv, mul_comm]]
        rw [div_le_one hchi_pow_pos]
        exact pow_le_pow_right₀ hchi_ge_one this
      calc q * ((moserChi d)⁻¹ ^ m * moserChi d ^ n) ≤ q * 1 :=
            mul_le_mul_of_nonneg_left hprod_le hq.le
        _ = q := mul_one q
        _ < 1 := hq1
    have hpre :=
      supersolution_preMoser_forward hd A (p := p_n)
        (r := moserRadius (n + 1)) (s := moserRadius n)
        hp_n hp_n_lt_one (moserRadius_pos (n + 1)) (moserRadius_succ_lt n)
        (moserRadius_le_one n) hu_pos hsuper
        (by simpa [p_n] using hInt_n)
    obtain ⟨hInt_succ, hNorm_succ⟩ := hpre
    refine ⟨?_, ?_⟩
    · have heq : moserChi d * p_n = moserExponentSeq d p₀ (n + 1) := by
        rw [moserExponentSeq_succ]
      rwa [heq] at hInt_succ
    · have heq_norm : superIterNormFwd (d := d) (u := u) p₀ (n + 1) =
          (∫ x in Metric.ball (0 : E) (moserRadius (n + 1)),
            |u x| ^ (moserChi d * p_n) ∂volume) ^
              (1 / (moserChi d * p_n)) := by
        simp [superIterNormFwd, superIterIntegralFwd, p_n, moserExponentSeq_succ]
      have heq_step : superStepConstFwd (d := d) A p₀ n =
          ((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
            (A.1.Λ * (p_n / (1 - p_n)) ^ 2 + 1)) ^ (1 / p_n) := by
        simp [superStepConstFwd, p_n]
      have hstep_nonneg : 0 ≤ superStepConstFwd (d := d) A p₀ n := by
        rw [heq_step]
        apply Real.rpow_nonneg
        apply mul_nonneg
        · exact div_nonneg
            (le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d)))
            (sq_nonneg _)
        · nlinarith [A.1.Λ_nonneg, sq_nonneg (p_n / (1 - p_n))]
      have hstep_bound :
          superIterNormFwd (d := d) (u := u) p₀ (n + 1) ≤
            superStepConstFwd (d := d) A p₀ n *
              superIterNormFwd (d := d) (u := u) p₀ n := by
        rw [heq_norm, heq_step]
        simpa [superIterNormFwd, superIterIntegralFwd, p_n] using hNorm_succ
      calc superIterNormFwd (d := d) (u := u) p₀ (n + 1)
          ≤ superStepConstFwd (d := d) A p₀ n *
              superIterNormFwd (d := d) (u := u) p₀ n := hstep_bound
        _ ≤ superStepConstFwd (d := d) A p₀ n *
              ((∏ i ∈ Finset.range n, superStepConstFwd (d := d) A p₀ i) *
                superIterNormFwd (d := d) (u := u) p₀ 0) := by
            exact mul_le_mul_of_nonneg_left hbound_n hstep_nonneg
        _ = (∏ i ∈ Finset.range (n + 1), superStepConstFwd (d := d) A p₀ i) *
              superIterNormFwd (d := d) (u := u) p₀ 0 := by
            rw [Finset.prod_range_succ]
            ring
end DeGiorgi
