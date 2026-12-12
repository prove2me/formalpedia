-- Prove2me | solution 1 for SymBoolFunc.endpoint_test_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:56.869775+00:00
-- url     : https://prove2.me/submissions/6c152cea-86c4-4c03-8d66-5706541960ca

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Theorems.hex_7b.hex_58.Thm_SymBoolFunc_geomTailPoly_basic
import Theorems.hex_fd.hex_bc.Thm_SymBoolFunc_geometric_tails_local
import Theorems.hex_84.hex_7d.Thm_SymBoolFunc_hasSum_sq_geomTail

section

namespace SymBoolFunc

open Polynomial Finset Metric
open scoped ComplexConjugate

/-- Lemma `lem:geometric-tails`, tail bound: `∑_{j ≥ 1} q^j |ψ_{m,q}(j)| ≤ q^{(m+2)/2}/(1-q)`. -/
theorem geometric_tails_sum (m : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun j : ℕ ↦ q ^ (j + 1) * ‖(geomTailPoly m q).eval ((j + 1 : ℕ) : ℂ)‖) ∧
      ∑' j : ℕ, q ^ (j + 1) * ‖(geomTailPoly m q).eval ((j + 1 : ℕ) : ℂ)‖ ≤
        q ^ (((m : ℝ) + 2) / 2) / (1 - q) := by
  have hA := hasSum_sq_geomTail m hq hq1
  have hB := hasSum_geometric_of_lt_one hq.le hq1
  set sq := Real.sqrt q with hsq
  have hsq0 : 0 < sq := Real.sqrt_pos.mpr hq
  have hsq2 : sq ^ 2 = q := Real.sq_sqrt hq.le
  set lam := sq ^ m with hlam
  have hlam0 : 0 < lam := pow_pos hsq0 m
  set ψ : ℕ → ℝ := fun j ↦ ‖(geomTailPoly m q).eval ((j + 1 : ℕ) : ℂ)‖ with hψ
  have hterm : ∀ j : ℕ, q ^ (j + 1) * ψ j ≤
      q / 2 * (lam * q ^ j + q ^ j * ψ j ^ 2 / lam) := by
    intro j
    have hqj : 0 ≤ q ^ j := pow_nonneg hq.le j
    have h : 0 ≤ q ^ j / lam * (lam - ψ j) ^ 2 := by positivity
    have e : q / 2 * (lam * q ^ j + q ^ j * ψ j ^ 2 / lam) - q ^ (j + 1) * ψ j =
        q / 2 * (q ^ j / lam * (lam - ψ j) ^ 2) := by
      field_simp; ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q / 2) h]
  have hsum : HasSum (fun j : ℕ ↦ q / 2 * (lam * q ^ j + q ^ j * ψ j ^ 2 / lam))
      (q / 2 * (lam * (1 - q)⁻¹ + q ^ m / (1 - q) / lam)) :=
    ((hB.mul_left lam).add (hA.div_const lam)).mul_left (q / 2)
  have hnn : ∀ j : ℕ, 0 ≤ q ^ (j + 1) * ψ j := fun j ↦ by positivity
  have hsumm : Summable (fun j : ℕ ↦ q ^ (j + 1) * ψ j) :=
    Summable.of_nonneg_of_le hnn hterm hsum.summable
  refine ⟨hsumm, (hsumm.tsum_le_tsum hterm hsum.summable).trans (le_of_eq ?_)⟩
  rw [hsum.tsum_eq]
  have hq1' : (0 : ℝ) < 1 - q := by linarith
  have hpow : q ^ (((m : ℝ) + 2) / 2) = q * lam := by
    have h1 : q ^ (((m : ℝ) + 2) / 2) = sq ^ (m + 2) := by
      rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      congr 1
      push_cast
      ring
    rw [h1, pow_add, hsq2, hlam]
    ring
  rw [hpow]
  field_simp
  rw [hlam, ← pow_mul, mul_comm m 2, pow_mul, hsq2]
  ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem choose_ratio_le {N t s : ℕ} (h2t : 2 * t < N) (hs : s ≤ t) :
    (N.choose (t - s) : ℝ) ≤ N.choose t * ((t : ℝ) / (N - t)) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : s ≤ t := by omega
    have hNt : (0 : ℝ) < N - t := by
      have : (t : ℝ) < N := by exact_mod_cast (by omega : t < N)
      linarith
    have hrec : (N.choose (t - (s + 1)) : ℝ) * (N - t + s + 1) =
        N.choose (t - s) * (t - s) := by
      have h := Nat.choose_succ_right_eq N (t - (s + 1))
      rw [show t - (s + 1) + 1 = t - s by omega] at h
      have h' : ((N.choose (t - s) * (t - s) : ℕ) : ℝ) =
          ((N.choose (t - (s + 1)) * (N - (t - (s + 1))) : ℕ) : ℝ) := by rw [h]
      push_cast [Nat.cast_sub (by omega : t - (s + 1) ≤ N), Nat.cast_sub (by omega : s + 1 ≤ t),
        Nat.cast_sub hs'] at h'
      linear_combination -h'
    have hratio : ((t : ℝ) - s) / (N - t + s + 1) ≤ t / (N - t) := by
      rw [div_le_div_iff₀ (by positivity) hNt]
      have : (s : ℝ) ≥ 0 := Nat.cast_nonneg s
      nlinarith
    have hpos : (0 : ℝ) < N - t + s + 1 := by positivity
    have heq : (N.choose (t - (s + 1)) : ℝ) = N.choose (t - s) * ((t - s) / (N - t + s + 1)) := by
      field_simp; linarith [hrec]
    rw [heq, pow_succ]
    have h0 : (0 : ℝ) ≤ (t - s) / (N - t + s + 1) := by
      apply div_nonneg _ hpos.le
      have : (s : ℝ) ≤ t := by exact_mod_cast hs'
      linarith
    calc (N.choose (t - s) : ℝ) * ((t - s) / (N - t + s + 1))
        ≤ N.choose t * ((t : ℝ) / (N - t)) ^ s * ((t : ℝ) / (N - t)) :=
          mul_le_mul (ih hs') hratio h0 (by positivity)
      _ = _ := by ring

theorem one_add_pow_sub_one_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1 + x) ^ m - 1 ≤ m * x * (1 + x) ^ m := by
  have h := geom_sum_mul (1 + x) m
  rw [add_sub_cancel_left] at h
  rw [← h]
  have hb : ∑ i ∈ range m, (1 + x) ^ i ≤ m * (1 + x) ^ m := by
    calc ∑ i ∈ range m, (1 + x) ^ i ≤ ∑ _i ∈ range m, (1 + x) ^ m :=
          sum_le_sum fun i hi ↦ pow_le_pow_right₀ (by linarith) (mem_range.mp hi).le
      _ = m * (1 + x) ^ m := by rw [sum_const, card_range, nsmul_eq_mul]
  nlinarith

theorem psi_local_le {L : ℕ} (hL : 1 ≤ L) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {j : ℂ}
    {V : ℝ} (hV : 1 ≤ V) (hj : ‖j‖ ≤ V) :
    ‖(geomTailPoly L q).eval j‖ ≤ 16 ^ L * (1 + V) ^ L := by
  refine (geometric_tails_local hL hq hq1 hV hj).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have : (1 - q) * V / L ≤ V := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem Lend_eq : Lend = 2000 := by unfold Lend; rfl

theorem one_le_Lend : 1 ≤ Lend := by rw [Lend_eq]; norm_num

theorem qZero_pos : 0 < qZero := by unfold qZero; norm_num
theorem qZero_lt_one : qZero < 1 := by unfold qZero; norm_num

theorem endTestPoly_eval (t u : ℕ) (i : ℂ) :
    (endTestPoly t u).eval i =
      (geomTailPoly Lend qZero).eval ((t : ℂ) - i) * (1 + ((t : ℂ) - i) / u) ^ (Lend + 1) := by
  simp only [endTestPoly, eval_mul, eval_comp, eval_sub, eval_C, eval_X, eval_pow, eval_add,
    eval_one]
  ring

theorem tail_numeric : qZero ^ (((Lend : ℝ) + 2) / 2) / (1 - qZero) ≤ 1 / 4 := by
  have h1 : ((Lend : ℝ) + 2) / 2 = ((1001 : ℕ) : ℝ) := by rw [Lend_eq]; norm_num
  rw [h1, Real.rpow_natCast]
  have h2 : qZero ^ 1001 ≤ Real.exp (-7) := by
    have h3 : qZero ≤ Real.exp (-(1 / 130)) := by
      have := Real.add_one_le_exp (-(1 / 130))
      unfold qZero; linarith
    calc qZero ^ 1001 ≤ Real.exp (-(1 / 130)) ^ 1001 :=
          pow_le_pow_left₀ qZero_pos.le h3 _
      _ = Real.exp (-(1001 / 130)) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (-7) := Real.exp_le_exp.mpr (by norm_num)
  have h4 : Real.exp (-7) ≤ 1 / 520 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    have h5 := Real.exp_one_gt_d9
    have h6 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    calc (520 : ℝ) ≤ 2.7182818283 ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h5.le 7
  have h7 : 1 - qZero = 1 / 130 := by unfold qZero; norm_num
  rw [h7, div_le_iff₀ (by norm_num)]
  linarith

theorem summable_shift_pow_geom (k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable fun j : ℕ ↦ ((j : ℝ) + 2) ^ k * q ^ (j + 1) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖q‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hq]; exact hq1)
  have h2 := (summable_nat_add_iff 2).mpr h
  refine (h2.div_const q).congr fun j ↦ ?_
  rcases eq_or_lt_of_le hq with h0 | h0
  · subst h0; simp
  · push_cast; field_simp; ring

/-- The left-tail term bound. -/
theorem left_term_le {t u s : ℕ} (hu : 1 ≤ u) (hs : 1 ≤ s) (hst : s ≤ t) :
    ‖(endTestPoly t u).eval ((t - s : ℕ) : ℂ)‖ ≤
      ‖(geomTailPoly Lend qZero).eval (s : ℂ)‖ +
        ((Lend : ℝ) + 1) * 16 ^ Lend * (1 + s) ^ (2 * Lend + 2) / u := by
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [endTestPoly_eval, show (t : ℂ) - ((t - s : ℕ) : ℂ) = (s : ℂ) by
    push_cast [Nat.cast_sub hst]; ring]
  have hfac : (1 + (s : ℂ) / u) ^ (Lend + 1) = (((1 + (s : ℝ) / u) ^ (Lend + 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [norm_mul, hfac, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  set x := (s : ℝ) / u with hx
  have hx0 : 0 ≤ x := by positivity
  have hxs : x ≤ s := by rw [hx, div_le_iff₀ (by linarith)]; nlinarith
  have hψ := psi_local_le one_le_Lend qZero_pos qZero_lt_one (V := s) hsR
    (by rw [Complex.norm_natCast])
  have hb := one_add_pow_sub_one_le hx0 (Lend + 1)
  have h1 : (1 + x) ^ (Lend + 1) ≤ (1 + s) ^ (Lend + 1) := pow_le_pow_left₀ (by positivity)
    (by linarith) _
  set P := ‖(geomTailPoly Lend qZero).eval (s : ℂ)‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  have key : P * ((1 + x) ^ (Lend + 1) - 1) ≤
      ((Lend : ℝ) + 1) * 16 ^ Lend * (1 + s) ^ (2 * Lend + 2) / u := by
    have h2 : (1 + x) ^ (Lend + 1) - 1 ≤ ((Lend : ℝ) + 1) * x * (1 + s) ^ (Lend + 1) := by
      refine hb.trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hpow1 : (1 : ℝ) ≤ (1 + x) ^ (Lend + 1) := one_le_pow₀ (by linarith)
    have hc : 0 ≤ (1 + x) ^ (Lend + 1) - 1 := by linarith
    calc P * ((1 + x) ^ (Lend + 1) - 1)
        ≤ 16 ^ Lend * (1 + s) ^ Lend * ((1 + x) ^ (Lend + 1) - 1) :=
          mul_le_mul_of_nonneg_right hψ hc
      _ ≤ 16 ^ Lend * (1 + s) ^ Lend * (((Lend : ℝ) + 1) * x * (1 + s) ^ (Lend + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((Lend : ℝ) + 1) * 16 ^ Lend * (1 + s) ^ (2 * Lend + 1) * s / u := by
          rw [hx]; ring
      _ ≤ ((Lend : ℝ) + 1) * 16 ^ Lend * (1 + s) ^ (2 * Lend + 2) / u := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hs1 : (s : ℝ) ≤ 1 + s := by linarith
          calc ((Lend : ℝ) + 1) * 16 ^ Lend * (1 + s) ^ (2 * Lend + 1) * s
              ≤ ((Lend : ℝ) + 1) * 16 ^ Lend * (1 + s) ^ (2 * Lend + 1) * (1 + s) :=
                mul_le_mul_of_nonneg_left hs1 (by positivity)
            _ = _ := by rw [show 2 * Lend + 2 = (2 * Lend + 1) + 1 by ring, pow_succ]; ring
  nlinarith

/-- The right-tail term bound. -/
theorem right_term_le {N t u s : ℕ} (hNtu : N = 2 * t + u) (hu : 1 ≤ u) (hs : 1 ≤ s) :
    ‖(endTestPoly t u).eval ((N - t + s : ℕ) : ℂ)‖ ≤ 32 ^ Lend * (1 + s) ^ (2 * Lend + 1) / u := by
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have harg : (t : ℂ) - ((N - t + s : ℕ) : ℂ) = -((u + s : ℕ) : ℂ) := by
    rw [hNtu]; push_cast [show 2 * t + u - t + s = t + u + s by omega]; ring
  rw [endTestPoly_eval, harg]
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
  have hfac : (1 + -((u + s : ℕ) : ℂ) / u) = ((-((s : ℝ) / u) : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [hfac, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity)]
  have hψ := psi_local_le one_le_Lend qZero_pos qZero_lt_one (V := (u + s : ℕ))
    (by push_cast; linarith) (by rw [norm_neg, Complex.norm_natCast])
  have hV : (1 : ℝ) + ((u + s : ℕ) : ℝ) ≤ 2 * u * (1 + s) := by push_cast; nlinarith
  have hψ' : ‖(geomTailPoly Lend qZero).eval (-((u + s : ℕ) : ℂ))‖ ≤
      16 ^ Lend * (2 * u * (1 + s)) ^ Lend :=
    hψ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hV _) (by positivity))
  have hsu : ((s : ℝ) / u) ^ (Lend + 1) ≤ (1 + s) ^ (Lend + 1) / u ^ (Lend + 1) := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by positivity)
  calc ‖(geomTailPoly Lend qZero).eval (-((u + s : ℕ) : ℂ))‖ * ((s : ℝ) / u) ^ (Lend + 1)
      ≤ 16 ^ Lend * (2 * u * (1 + s)) ^ Lend * ((1 + s) ^ (Lend + 1) / u ^ (Lend + 1)) :=
        mul_le_mul hψ' hsu (by positivity) (by positivity)
    _ = 32 ^ Lend * (1 + s) ^ (2 * Lend + 1) / u := by
        rw [show (32 : ℝ) = 16 * 2 by norm_num, mul_pow, mul_pow, mul_pow]
        field_simp
        ring

/-- The elementary endpoint test of Section 10.2: the moment of `Z'` against `φ` is nonzero. -/
theorem endpoint_test_nonzero__sol :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ (N t : ℕ) (Z' : ℕ → ℂ), 2 * t < N → U₀ ≤ ((N - 2 * t : ℕ) : ℝ) →
      (t : ℝ) / (N - t) ≤ qZero → (∀ i ≤ N, ‖Z' i‖ ≤ 2) →
      (∀ i, t < i → i < N - t → Z' i = 0) → ‖Z' t‖ = 2 →
      ∑ i ∈ range (N + 1), (-1 : ℂ) ^ i * (N.choose i : ℂ) *
        (endTestPoly t (N - 2 * t)).eval (i : ℂ) * Z' i ≠ 0 := by
  set c₁ : ℕ → ℝ := fun j ↦ ((Lend : ℝ) + 1) * 16 ^ Lend * ((j : ℝ) + 2) ^ (2 * Lend + 2) *
    qZero ^ (j + 1) with hc₁
  set c₂ : ℕ → ℝ := fun j ↦ 32 ^ Lend * ((j : ℝ) + 2) ^ (2 * Lend + 1) * qZero ^ (j + 1)
    with hc₂
  have hs₁ : Summable c₁ := by
    have := (summable_shift_pow_geom (2 * Lend + 2) qZero_pos.le qZero_lt_one).mul_left
      (((Lend : ℝ) + 1) * 16 ^ Lend)
    refine this.congr fun j ↦ ?_
    simp only [hc₁]; ring
  have hs₂ : Summable c₂ := by
    have := (summable_shift_pow_geom (2 * Lend + 1) qZero_pos.le qZero_lt_one).mul_left
      ((32 : ℝ) ^ Lend)
    refine this.congr fun j ↦ ?_
    simp only [hc₂]; ring
  have hc₁0 : ∀ j, 0 ≤ c₁ j := fun j ↦ by simp only [hc₁]; have := qZero_pos; positivity
  have hc₂0 : ∀ j, 0 ≤ c₂ j := fun j ↦ by simp only [hc₂]; have := qZero_pos; positivity
  set B := ∑' j, c₁ j + ∑' j, c₂ j with hB
  have hB0 : 0 ≤ B := add_nonneg (tsum_nonneg hc₁0) (tsum_nonneg hc₂0)
  obtain ⟨hsumψ, hψtail⟩ := geometric_tails_sum Lend qZero_pos qZero_lt_one
  have hA : ∑' j : ℕ, qZero ^ (j + 1) *
      ‖(geomTailPoly Lend qZero).eval ((j + 1 : ℕ) : ℂ)‖ ≤ 1 / 4 :=
    hψtail.trans tail_numeric
  refine ⟨4 * B + 1, by positivity, ?_⟩
  intro N t Z' h2t hU hq hZb hZ0 hZt
  set u := N - 2 * t with hu
  have huR1 : (1 : ℝ) ≤ u := le_trans (by linarith) hU
  have hu1 : 1 ≤ u := by exact_mod_cast huR1
  have huR : (0 : ℝ) < u := by linarith
  have hBu : B / u ≤ 1 / 4 := by rw [div_le_iff₀ huR]; linarith
  have hNtu : N = 2 * t + u := by omega
  have hq' : ∀ s : ℕ, ((t : ℝ) / (N - t)) ^ s ≤ qZero ^ s := fun s ↦
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by
      have : (t : ℝ) < N := by exact_mod_cast (by omega : t < N)
      linarith)) hq s
  set a : ℕ → ℂ := fun i ↦ (-1 : ℂ) ^ i * (N.choose i : ℂ) * (endTestPoly t u).eval (i : ℂ) *
    Z' i with ha
  have hnorm_a : ∀ i ≤ N, ‖a i‖ ≤ 2 * N.choose i * ‖(endTestPoly t u).eval (i : ℂ)‖ := by
    intro i hi
    simp only [ha, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have := hZb i hi
    calc (N.choose i : ℝ) * ‖(endTestPoly t u).eval (i : ℂ)‖ * ‖Z' i‖
        ≤ (N.choose i : ℝ) * ‖(endTestPoly t u).eval (i : ℂ)‖ * 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  -- the decomposition
  have hsplit : ∑ i ∈ range (N + 1), a i =
      a t + (∑ i ∈ range t, a i + ∑ i ∈ Ico (N - t) (N + 1), a i) := by
    rw [← sum_range_add_sum_Ico _ (by omega : t + 1 ≤ N + 1), sum_range_succ,
      ← sum_Ico_consecutive _ (by omega : t + 1 ≤ N - t) (by omega : N - t ≤ N + 1)]
    have h0 : ∑ i ∈ Ico (t + 1) (N - t), a i = 0 := sum_eq_zero fun i hi ↦ by
      have := mem_Ico.mp hi
      simp only [ha, hZ0 i (by omega) (by omega), mul_zero]
    rw [h0]; ring
  -- the main term
  have hmain : ‖a t‖ = 2 * N.choose t := by
    have hφ : (endTestPoly t u).eval (t : ℂ) = 1 := by
      rw [endTestPoly_eval, sub_self, (geomTailPoly_basic Lend qZero_pos qZero_lt_one).2]
      simp
    simp only [ha, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, hφ, hZt]
    ring
  -- the left tail
  have hleft : ‖∑ i ∈ range t, a i‖ ≤ 2 * N.choose t * (1 / 4 + (∑' j, c₁ j) / u) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_range_reflect]
    have hterm : ∀ s ∈ range t, ‖a (t - 1 - s)‖ ≤ 2 * N.choose t *
        (qZero ^ (s + 1) * ‖(geomTailPoly Lend qZero).eval ((s + 1 : ℕ) : ℂ)‖ + c₁ s / u) := by
      intro s hs
      have hs' := mem_range.mp hs
      have hidx : t - 1 - s = t - (s + 1) := by omega
      rw [hidx]
      refine (hnorm_a _ (by omega)).trans ?_
      have hl := left_term_le (t := t) hu1 (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ t)
      have hc := choose_ratio_le (N := N) h2t (by omega : s + 1 ≤ t)
      have hc' : (N.choose (t - (s + 1)) : ℝ) ≤ N.choose t * qZero ^ (s + 1) :=
        hc.trans (mul_le_mul_of_nonneg_left (hq' _) (Nat.cast_nonneg _))
      have hcast : (1 : ℝ) + ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 2 := by push_cast; ring
      rw [hcast] at hl
      calc 2 * (N.choose (t - (s + 1)) : ℝ) * ‖(endTestPoly t u).eval ((t - (s + 1) : ℕ) : ℂ)‖
          ≤ 2 * (N.choose t * qZero ^ (s + 1)) *
            (‖(geomTailPoly Lend qZero).eval ((s + 1 : ℕ) : ℂ)‖ +
              ((Lend : ℝ) + 1) * 16 ^ Lend * ((s : ℝ) + 2) ^ (2 * Lend + 2) / u) := by
            gcongr
            exact mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _)
              (pow_nonneg qZero_pos.le _))
          _ = _ := by simp only [hc₁]; ring
    calc ∑ s ∈ range t, ‖a (t - 1 - s)‖
        ≤ ∑ s ∈ range t, 2 * N.choose t *
          (qZero ^ (s + 1) * ‖(geomTailPoly Lend qZero).eval ((s + 1 : ℕ) : ℂ)‖ + c₁ s / u) :=
          sum_le_sum hterm
      _ = 2 * N.choose t * (∑ s ∈ range t, qZero ^ (s + 1) *
            ‖(geomTailPoly Lend qZero).eval ((s + 1 : ℕ) : ℂ)‖ + (∑ s ∈ range t, c₁ s) / u) := by
          rw [← mul_sum, sum_add_distrib, sum_div]
      _ ≤ 2 * N.choose t * (1 / 4 + (∑' j, c₁ j) / u) := by
          gcongr
          · refine le_trans ?_ hA
            exact hsumψ.sum_le_tsum _ fun j _ ↦
              mul_nonneg (pow_nonneg qZero_pos.le _) (norm_nonneg _)
          · exact hs₁.sum_le_tsum _ fun j _ ↦ hc₁0 j
  -- the right tail
  have hright : ‖∑ i ∈ Ico (N - t) (N + 1), a i‖ ≤ 2 * N.choose t * ((∑' j, c₂ j) / u) := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_Ico_eq_sum_range, show N + 1 - (N - t) = t + 1 by omega, sum_range_succ']
    have h0 : ‖a (N - t + 0)‖ = 0 := by
      have hφ0 : (endTestPoly t u).eval ((N - t + 0 : ℕ) : ℂ) = 0 := by
        rw [endTestPoly_eval]
        have : (1 : ℂ) + ((t : ℂ) - ((N - t + 0 : ℕ) : ℂ)) / u = 0 := by
          rw [hNtu]
          push_cast [show 2 * t + u - t + 0 = t + u by omega]
          have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
          field_simp; ring
        rw [this, zero_pow (by omega), mul_zero]
      simp only [ha, hφ0, mul_zero, zero_mul, norm_zero]
    rw [h0, add_zero]
    have hterm : ∀ s ∈ range t, ‖a (N - t + (s + 1))‖ ≤ 2 * N.choose t * (c₂ s / u) := by
      intro s hs
      have hs' := mem_range.mp hs
      refine (hnorm_a _ (by omega)).trans ?_
      have hr := right_term_le (N := N) (t := t) (u := u) hNtu hu1 (by omega : 1 ≤ s + 1)
      have hsymm : N.choose (N - t + (s + 1)) = N.choose (t - (s + 1)) := by
        rw [show N - t + (s + 1) = N - (t - (s + 1)) by omega, Nat.choose_symm (by omega)]
      have hc := choose_ratio_le (N := N) h2t (by omega : s + 1 ≤ t)
      have hc' : (N.choose (N - t + (s + 1)) : ℝ) ≤ N.choose t * qZero ^ (s + 1) := by
        rw [hsymm]; exact hc.trans (mul_le_mul_of_nonneg_left (hq' _) (Nat.cast_nonneg _))
      have hcast : (1 : ℝ) + ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 2 := by push_cast; ring
      rw [hcast] at hr
      calc 2 * (N.choose (N - t + (s + 1)) : ℝ) *
            ‖(endTestPoly t u).eval ((N - t + (s + 1) : ℕ) : ℂ)‖
          ≤ 2 * (N.choose t * qZero ^ (s + 1)) *
              (32 ^ Lend * ((s : ℝ) + 2) ^ (2 * Lend + 1) / u) := by
            gcongr
            exact mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _)
              (pow_nonneg qZero_pos.le _))
          _ = _ := by simp only [hc₂]; ring
    calc ∑ s ∈ range t, ‖a (N - t + (s + 1))‖ ≤ ∑ s ∈ range t, 2 * N.choose t * (c₂ s / u) :=
          sum_le_sum hterm
      _ = 2 * N.choose t * ((∑ s ∈ range t, c₂ s) / u) := by rw [← mul_sum, sum_div]
      _ ≤ 2 * N.choose t * ((∑' j, c₂ j) / u) := by
          gcongr
          exact hs₂.sum_le_tsum _ fun j _ ↦ hc₂0 j
  -- conclusion
  intro hzero
  have hT := congrArg norm hsplit
  rw [show (∑ i ∈ range (N + 1), (-1 : ℂ) ^ i * (N.choose i : ℂ) *
    (endTestPoly t (N - 2 * t)).eval (i : ℂ) * Z' i) = ∑ i ∈ range (N + 1), a i from rfl]
    at hzero
  rw [hzero, norm_zero] at hT
  have htri : ‖a t‖ ≤ ‖a t + (∑ i ∈ range t, a i + ∑ i ∈ Ico (N - t) (N + 1), a i)‖ +
      (‖∑ i ∈ range t, a i‖ + ‖∑ i ∈ Ico (N - t) (N + 1), a i‖) := by
    have := norm_sub_le (a t + (∑ i ∈ range t, a i + ∑ i ∈ Ico (N - t) (N + 1), a i))
      (∑ i ∈ range t, a i + ∑ i ∈ Ico (N - t) (N + 1), a i)
    rw [add_sub_cancel_right] at this
    exact this.trans (add_le_add le_rfl (norm_add_le _ _))
  have hCt : (0 : ℝ) < N.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have hBsplit : (∑' j, c₁ j) / u + (∑' j, c₂ j) / u = B / u := by rw [hB, add_div]
  rw [← hT, hmain] at htri
  nlinarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.endpoint_test_nonzero__sol := @SymBoolFunc.endpoint_test_nonzero__sol
