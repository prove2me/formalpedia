-- Prove2me | Definitions.hex_05.hex_8e.Def_RNotes_P2M_PartI_lemma_18_2_1_a
-- name    : RNotes_P2M_PartI_lemma_18_2_1_a
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:31:03.278415+00:00
-- url     : https://prove2.me/theorems/058ec2df-06d7-5100-a030-50b5ee5b7507
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_18_2_1_a
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_18_2_1_a` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_18_2_1_a of the rnote repository at d8d674d3.

import Definitions.hex_50.hex_cf.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticY
import Definitions.hex_b8.hex_48.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticZ
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_fa.hex_be.Def_RNotes_PartI_Chapter05_ThetaConstants
import Definitions.hex_6a.hex_f0.Def_RNotes_PartIII_Basic_QSeries
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_82.hex_ff.Def_RNotes_P2M_PartI_lemma_18_2_1_a_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open RNotes
open RNotes.PartIII.Basic.QSeries
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_18_2_1_a`

Title: Alternating hyperbolic moment of order 0.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Lemma 18.2.1, p. 399.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

/-- The positivity and summability conjuncts of Lemma 18.2.1 (public, for
`lemma_18_2_1_b`--`e`). -/
theorem ch18_lemma_prelude (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ch18EllipticZ x ∧ 0 < ch18EllipticY x ∧
    Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * x ^ n) ∧
    Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * (1 - x) ^ n) := by
  have hcoeff_nonneg : ∀ n : ℕ, 0 ≤ ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) := by
    intro n; positivity
  have hcoeff_le_one : ∀ n : ℕ, ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) ≤ 1 := by
    intro n
    have hnat : Nat.choose (2 * n) n ≤ 4 ^ n := Nat.centralBinom_le_four_pow n
    have hreal : (Nat.choose (2 * n) n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast hnat
    have hsq : (Nat.choose (2 * n) n : ℝ) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 := by
      have hnonneg : (0 : ℝ) ≤ (Nat.choose (2 * n) n : ℝ) := by positivity
      nlinarith [hreal, hnonneg]
    have h16 : ((4 : ℝ) ^ n) ^ 2 = (16 : ℝ) ^ n := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      rw [mul_comm]
    rw [← h16, div_le_one (by positivity)]
    exact hsq
  have hsumm : ∀ t : ℝ, 0 < t → t < 1 →
      Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * t ^ n) := by
    intro t ht0 ht1
    have hgeom : Summable (fun n : ℕ => t ^ n) := summable_geometric_of_lt_one ht0.le ht1
    refine hgeom.of_norm_bounded ?_
    intro n
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hcoeff_nonneg n),
      abs_of_nonneg (pow_nonneg ht0.le n)]
    calc
      ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * t ^ n
          ≤ 1 * t ^ n := by gcongr; exact hcoeff_le_one n
      _ = t ^ n := one_mul _
  have hZpos : 0 < ch18EllipticZ x := by
    have hs := hsumm x hx0 hx1
    have hnonneg : ∀ j : ℕ, j ≠ 0 → 0 ≤ ((Nat.choose (2 * j) j : ℝ) ^ 2 / (16 : ℝ) ^ j) * x ^ j := by
      intro j _
      exact mul_nonneg (hcoeff_nonneg j) (pow_nonneg hx0.le j)
    have hle := hs.le_tsum 0 hnonneg
    simp only [ch18EllipticZ, Nat.choose_zero_right, pow_zero, mul_one] at hle
    norm_num at hle
    unfold ch18EllipticZ
    linarith
  have hZpos_1x : 0 < ch18EllipticZ (1 - x) := by
    have hs := hsumm (1 - x) (by linarith) (by linarith)
    have hnonneg : ∀ j : ℕ, j ≠ 0 → 0 ≤ ((Nat.choose (2 * j) j : ℝ) ^ 2 / (16 : ℝ) ^ j) * (1 - x) ^ j := by
      intro j _
      exact mul_nonneg (hcoeff_nonneg j) (pow_nonneg (by linarith) j)
    have hle := hs.le_tsum 0 hnonneg
    simp only [ch18EllipticZ, Nat.choose_zero_right, pow_zero, mul_one] at hle
    norm_num at hle
    unfold ch18EllipticZ
    linarith
  have hYpos : 0 < ch18EllipticY x := by
    unfold ch18EllipticY
    exact div_pos (mul_pos Real.pi_pos hZpos_1x) hZpos
  exact ⟨hZpos, hYpos, hsumm x hx0 hx1, hsumm (1 - x) (by linarith) (by linarith)⟩

/-- The elliptic nome of `√x` is the theta nome `exp(-Y(x))`. -/
theorem ch18_ellipticNome_eq (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ellipticNome (Real.sqrt x) = Real.exp (-ch18EllipticY x) := by
  have hZx_pos : 0 < ch18EllipticZ x := (ch18_lemma_prelude x hx0 hx1).1
  have hK := ch18_K_series x hx0 hx1
  unfold ellipticNome ratioNome
  have hcompl : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt x) = Real.sqrt (1 - x) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt hx0.le]
  rw [hcompl, ch18_K_series (1 - x) (by linarith) (by linarith), hK]
  have hfrac : (Real.pi / 2 * ch18EllipticZ (1 - x)) / (Real.pi / 2 * ch18EllipticZ x)
      = ch18EllipticZ (1 - x) / ch18EllipticZ x := by
    field_simp [ne_of_gt hZx_pos]
  rw [hfrac]
  unfold ch18EllipticY
  ring_nf

/-- The elliptic nome of `x` is the theta nome `exp(-Y(x))`. -/
theorem ch18_nome_thetaThree (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ch18EllipticZ x = thetaThree (Real.exp (-ch18EllipticY x)) ^ 2 := by
  have hk0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hk1 : Real.sqrt x < 1 := by
    simpa using (Real.sqrt_lt_sqrt hx0.le hx1)
  obtain ⟨hq0, hq1, hk, hc, hKth⟩ := elliptic_nome_uniformization (Real.sqrt x) hk0 hk1
  have hK := ch18_K_series x hx0 hx1
  have hZ_eq : ch18EllipticZ x = thetaThree (ellipticNome (Real.sqrt x)) ^ 2 := by
    have h1 : Real.pi / 2 * ch18EllipticZ x
        = Real.pi / 2 * thetaThree (ellipticNome (Real.sqrt x)) ^ 2 := by
      rw [← hK, hKth]
    exact mul_left_cancel₀ (by positivity : (Real.pi / 2 : ℝ) ≠ 0) h1
  rw [hZ_eq, ch18_ellipticNome_eq x hx0 hx1]

/-- The modulus `√x` is the theta modulus at the theta nome. -/
theorem ch18_sqrt_eq_thetaModulus (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sqrt x = thetaModulus (Real.exp (-ch18EllipticY x)) := by
  have hk0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hk1 : Real.sqrt x < 1 := by
    simpa using (Real.sqrt_lt_sqrt hx0.le hx1)
  obtain ⟨hq0, hq1, hk, hc, hKth⟩ := elliptic_nome_uniformization (Real.sqrt x) hk0 hk1
  rw [← ch18_ellipticNome_eq x hx0 hx1]
  exact hk

/-- The unit product `(p;Q)_∞ (-p;Q)_∞ (-Q;Q)_∞ = 1` at `Q = p^2`. -/
theorem ch18_unit_product (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    qPochhammerInfinity (p : ℂ) ((p:ℂ)^2) * qPochhammerInfinity (-(p : ℂ)) ((p:ℂ)^2) *
      qPochhammerInfinity (-((p:ℂ)^2)) ((p:ℂ)^2) = 1 := by
  have hpq : ‖(p : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]; exact hp1
  have hpQ : ‖(p : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]
    nlinarith [hp0, hp1]
  set Q : ℂ := (p : ℂ) ^ 2 with hQdef
  have hQ4 : ‖Q ^ 2‖ < 1 := by
    rw [show Q ^ 2 = (p : ℂ) ^ 4 by rw [hQdef]; ring, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp0]
    exact pow_lt_one₀ hp0.le hp1 (by norm_num)
  -- The three product identities.
  have h1 : qPochhammerInfinity (p : ℂ) Q * qPochhammerInfinity (-(p : ℂ)) Q
      = qPochhammerInfinity Q (Q ^ 2) := by
    have h := qPochhammerInfinity_mul_neg (p : ℂ) Q hpQ
    rwa [show (p : ℂ) ^ 2 = Q by rw [hQdef]] at h
  have h2 : qPochhammerInfinity Q Q * qPochhammerInfinity (-Q) Q
      = qPochhammerInfinity (Q ^ 2) (Q ^ 2) :=
    qPochhammerInfinity_mul_neg Q Q hpQ
  have h3 : qPochhammerInfinity Q Q
      = qPochhammerInfinity Q (Q ^ 2) * qPochhammerInfinity (Q ^ 2) (Q ^ 2) := by
    have h := qPochhammerInfinity_even_odd Q Q hpQ
    rw [show Q * Q = Q ^ 2 by ring] at h
    exact h
  have hE0 : qPochhammerInfinity (Q ^ 2) (Q ^ 2) ≠ 0 := by
    apply qPochhammerInfinity_ne_zero_of_finiteQPoch
    · exact hQ4
    · intro n
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ hQ4 hQ4 n
  have hDCE : qPochhammerInfinity Q (Q ^ 2) * qPochhammerInfinity (-Q) Q *
      qPochhammerInfinity (Q ^ 2) (Q ^ 2) = qPochhammerInfinity (Q ^ 2) (Q ^ 2) := by
    calc
      qPochhammerInfinity Q (Q ^ 2) * qPochhammerInfinity (-Q) Q *
          qPochhammerInfinity (Q ^ 2) (Q ^ 2)
          = (qPochhammerInfinity Q (Q ^ 2) * qPochhammerInfinity (Q ^ 2) (Q ^ 2)) *
              qPochhammerInfinity (-Q) Q := by ring
      _ = qPochhammerInfinity Q Q * qPochhammerInfinity (-Q) Q := by rw [← h3]
      _ = qPochhammerInfinity (Q ^ 2) (Q ^ 2) := h2
  have hDC : qPochhammerInfinity Q (Q ^ 2) * qPochhammerInfinity (-Q) Q = 1 := by
    have h' : qPochhammerInfinity Q (Q ^ 2) * qPochhammerInfinity (-Q) Q *
        qPochhammerInfinity (Q ^ 2) (Q ^ 2) = 1 * qPochhammerInfinity (Q ^ 2) (Q ^ 2) := by
      rw [one_mul]; exact hDCE
    exact mul_right_cancel₀ hE0 h'
  change qPochhammerInfinity (p : ℂ) Q * qPochhammerInfinity (-(p : ℂ)) Q *
      qPochhammerInfinity (-Q) Q = 1
  rw [h1]
  exact hDC

theorem lemma_18_2_1_a (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ch18EllipticZ x ∧ 0 < ch18EllipticY x ∧
      Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * x ^ n) ∧
      Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * (1 - x) ^ n) ∧
      HasSum (fun n : ℕ => (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) ^ 0 / Real.sinh (((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x / 2))
        (ch18EllipticZ x ^ 1 * (1) * Real.sqrt x / 2) := by
  obtain ⟨hZ0, hY0, hsumm_x, hsumm_1x⟩ := ch18_lemma_prelude x hx0 hx1
  refine ⟨hZ0, hY0, hsumm_x, hsumm_1x, ?_⟩
  -- Set up the nome q = exp(-Y) and the base Q = q^2.
  set q : ℝ := Real.exp (-ch18EllipticY x) with hqdef
  have hq0 : 0 < q := by rw [hqdef]; exact Real.exp_pos _
  have hq1 : q < 1 := by rw [hqdef, Real.exp_lt_one_iff]; linarith
  have hqnorm : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hq0
  have hq2norm : ‖(q : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, hqnorm]
    exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq3norm : ‖(q : ℂ) ^ 3‖ < 1 := by
    rw [norm_pow, hqnorm]
    exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  -- The 1ψ1 summation at A = q, B = q^3, Q = q^2, z = -q.
  have hDomain : RNotes.PartII.Chapter03.RamanujanOnePsiOne.Domain (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ)) := by
    have hdiv : (q : ℂ) ^ 3 / ((q : ℂ) * (-(q : ℂ))) = -(q : ℂ) := by
      field_simp [hqne]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [norm_pow, hqnorm]
      nlinarith [hq0, hq1]
    · rw [norm_neg, hqnorm]
      exact hq1
    · rw [hdiv, norm_neg, hqnorm]
      exact hq1
    · exact hqne
    · exact pow_ne_zero 3 hqne
    · exact pow_ne_zero 2 hqne
    · exact neg_ne_zero.mpr hqne
  have hDen : RNotes.PartII.Chapter03.RamanujanOnePsiOne.DenominatorAdmissible (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) := by
    refine ⟨?_, ?_⟩
    · intro n
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ hq3norm hq2norm n
    · intro n
      have hQA : (q : ℂ) ^ 2 / (q : ℂ) = (q : ℂ) := by
        field_simp [hqne]
      rw [hQA]
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ (by rw [hqnorm]; exact hq1) hq2norm n
  have hpsi := RNotes.PartII.Chapter03.RamanujanOnePsiOne.onePsiOne hDomain hDen
  -- The common denominator `1 - q^(2n+1)` is nonzero.
  have hne2 : ∀ n : ℕ, 1 - (q : ℂ) ^ (2 * n + 1) ≠ 0 := by
    intro n h
    have hnorm : ‖(q : ℂ) ^ (2 * n + 1)‖ < 1 := by
      rw [norm_pow, hqnorm]
      exact pow_lt_one₀ hq0.le hq1 (by omega)
    rw [← sub_eq_zero.mp h] at hnorm
    simp at hnorm
  -- The positive half, as a HasSum with the literal telescoping summand.
  have hpos : HasSum (fun n : ℕ => (1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)))
      (RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveSeries (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ))) := by
    have hpos_eq : ∀ n : ℕ,
        RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveTerm (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ)) n
          = (1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)) := by
      intro n
      have hshift := RNotes.finiteQPoch_parameter_shift (q : ℂ) ((q : ℂ) ^ 2) n
      have hparam : (q : ℂ) * ((q : ℂ) ^ 2) = (q : ℂ) ^ 3 := by ring
      have hqpow : (q : ℂ) * ((q : ℂ) ^ 2) ^ n = (q : ℂ) ^ (2 * n + 1) := by
        rw [← pow_mul, pow_succ']
      rw [hparam, hqpow] at hshift
      have hne1 : Upstream.finiteQPoch ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) n ≠ 0 :=
        RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ hq3norm hq2norm n
      have hratio : Upstream.finiteQPoch (q : ℂ) ((q : ℂ) ^ 2) n /
          Upstream.finiteQPoch ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) n
            = (1 - (q : ℂ)) / (1 - (q : ℂ) ^ (2 * n + 1)) := by
        rw [div_eq_div_iff hne1 (hne2 n)]
        linear_combination -hshift
      unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveTerm
      rw [hratio, div_mul_eq_mul_div]
    exact (RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveTerm_summable hDomain hDen).hasSum.congr_fun (fun n => (hpos_eq n).symm)
  -- The negative half, with the same summand.
  have hneg : HasSum (fun n : ℕ => (1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)))
      (RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeSeries (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ))) := by
    have hneg_eq : ∀ n : ℕ,
        RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeTerm (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ)) n
          = (1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)) := by
      intro n
      have hshift := RNotes.finiteQPoch_parameter_shift ((q : ℂ)⁻¹) ((q : ℂ) ^ 2) (n + 1)
      have hparam : (q : ℂ)⁻¹ * ((q : ℂ) ^ 2) = (q : ℂ) := by field_simp [hqne]
      have hqpow : (q : ℂ)⁻¹ * ((q : ℂ) ^ 2) ^ (n + 1) = (q : ℂ) ^ (2 * n + 1) := by
        rw [← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ]
        field_simp [hqne]
      rw [hparam, hqpow] at hshift
      have hne1 : Upstream.finiteQPoch (q : ℂ) ((q : ℂ) ^ 2) (n + 1) ≠ 0 :=
        RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ (by rw [hqnorm]; exact hq1) hq2norm (n + 1)
      have hratio : Upstream.finiteQPoch ((q : ℂ)⁻¹) ((q : ℂ) ^ 2) (n + 1) /
          Upstream.finiteQPoch (q : ℂ) ((q : ℂ) ^ 2) (n + 1)
            = (1 - (q : ℂ)⁻¹) / (1 - (q : ℂ) ^ (2 * n + 1)) := by
        rw [div_eq_div_iff hne1 (hne2 n)]
        linear_combination -hshift
      have hQB : (q : ℂ) ^ 2 / (q : ℂ) ^ 3 = (q : ℂ)⁻¹ := by
        field_simp [hqne] <;> ring
      have hQA : (q : ℂ) ^ 2 / (q : ℂ) = (q : ℂ) := by
        field_simp [hqne]
      have hBAz : (q : ℂ) ^ 3 / ((q : ℂ) * (-(q : ℂ))) = -(q : ℂ) := by
        field_simp [hqne]
      unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeTerm
      rw [hQB, hQA, hBAz, hratio, div_mul_eq_mul_div]
      congr 1
      linear_combination (-(q : ℂ)) ^ n * inv_mul_cancel₀ hqne
    exact (RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeTerm_summable hDomain hDen).hasSum.congr_fun (fun n => (hneg_eq n).symm)
  -- Nonvanishing of `1 - q`, in both ℝ and ℂ.
  have h1mq_real : (1 : ℝ) - q ≠ 0 := by linarith
  have h1mq : (1 : ℂ) - (q : ℂ) ≠ 0 := by
    exact_mod_cast h1mq_real
  -- The product side, scaled by `q^{1/2}/(1-q)`.
  have hprod : (Real.sqrt q : ℂ) / (1 - (q : ℂ)) *
      RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ))
      = ((ch18EllipticZ x * Real.sqrt x / 2 : ℝ) : ℂ) := by
    let Q : ℂ := (q : ℂ) ^ 2
    let E : ℂ := qPochhammerInfinity Q Q
    let P : ℂ := qPochhammerInfinity (q : ℂ) Q
    let M : ℂ := qPochhammerInfinity (-(q : ℂ)) Q
    let L : ℂ := qPochhammerInfinity (-Q) Q
    let Er : ℝ := realQPoch (q ^ 2) (q ^ 2)
    let Lr : ℝ := realQPoch (-(q ^ 2)) (q ^ 2)
    have hq2abs : |q ^ 2| < 1 := by
      have h := hq2norm
      rw [norm_pow, hqnorm] at h
      rw [abs_of_pos (sq_pos_of_pos hq0)]
      simpa [sq] using h
    have hQnorm : ‖Q‖ < 1 := by simpa [Q] using hq2norm
    have hPML : P * M * L = 1 := by
      simpa [P, M, L, Q] using ch18_unit_product q hq0 hq1
    have hL : L ≠ 0 := by
      intro h
      rw [h] at hPML
      simpa using hPML
    have hPM : P * M = L⁻¹ := by
      field_simp [hL]
      exact hPML
    have hPM2 : P ^ 2 * M ^ 2 = 1 / L ^ 2 := by
      rw [← mul_pow, hPM]
      ring
    have hQreal : Q = ((q ^ 2 : ℝ) : ℂ) := by
      simp only [Q]
      push_cast
      ring
    have hE_eq : E = (Er : ℂ) := by
      simp only [E, Er, hQreal]
      exact (ofReal_realQPoch (q ^ 2) (q ^ 2) hq2abs).symm
    have hL_eq : L = (Lr : ℂ) := by
      have h := ofReal_realQPoch (-(q ^ 2)) (q ^ 2) hq2abs
      rw [show L = qPochhammerInfinity ((-(q ^ 2) : ℝ) : ℂ) ((q ^ 2 : ℝ) : ℂ) by
        simp only [L, hQreal, Complex.ofReal_neg]]
      exact h.symm
    -- Evaluate the four q-Pochhammer factors of `productValue`.
    have hprod_eval : RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue (q : ℂ) ((q : ℂ) ^ 3) Q (-(q : ℂ))
        = E * E * L * (2 * L) / ((P / (1 - (q : ℂ))) * P * M * M) := by
      unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
      have hQne : Q ≠ 0 := by simp only [Q]; exact pow_ne_zero 2 hqne
      have hq3div : (q : ℂ) ^ 3 / (q : ℂ) = Q := by
        simp only [Q]; field_simp [hqne]
      have hqAz : (q : ℂ) * (-(q : ℂ)) = -Q := by
        simp only [Q]; ring
      have hQAz : Q / ((q : ℂ) * (-(q : ℂ))) = -1 := by
        rw [hqAz]; field_simp [hQne]
      have hQq : Q / (q : ℂ) = (q : ℂ) := by
        simp only [Q]; field_simp [hqne]
      have hq3Az : (q : ℂ) ^ 3 / ((q : ℂ) * (-(q : ℂ))) = -(q : ℂ) := by
        rw [hqAz]; field_simp [hQne]; ring
      have hX : qPochhammerInfinity ((q : ℂ) ^ 3) Q = P / (1 - (q : ℂ)) := by
        have h := qPochhammerInfinity_one_step (q : ℂ) Q hQnorm
        rw [show (q : ℂ) * Q = (q : ℂ) ^ 3 by simp only [Q]; ring] at h
        have hP : P = (1 - (q : ℂ)) * qPochhammerInfinity ((q : ℂ) ^ 3) Q := h
        rw [hP, mul_div_cancel_left₀ _ h1mq]
      rw [hq3div, hQAz, hQq, hq3Az, hqAz,
        show qPochhammerInfinity (-1 : ℂ) Q = 2 * L from
          qPochhammerInfinity_neg_one_shift Q hQnorm, hX]
    -- The algebra, using `P*M*L = 1`.
    have hprod_alg : E * E * L * (2 * L) / ((P / (1 - (q : ℂ))) * P * M * M)
        = 2 * (1 - (q : ℂ)) * E ^ 2 * L ^ 4 := by
      have hden : (P / (1 - (q : ℂ))) * P * M * M = (P * M) ^ 2 / (1 - (q : ℂ)) := by
        ring
      rw [hden, hPM]
      field_simp [h1mq, hL, pow_ne_zero 2 (inv_ne_zero hL)]
    have hprod_final : (Real.sqrt q : ℂ) / (1 - (q : ℂ)) *
        RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ))
        = ((2 * Real.sqrt q * Er ^ 2 * Lr ^ 4 : ℝ) : ℂ) := by
      rw [hprod_eval, hprod_alg, hE_eq, hL_eq]
      push_cast
      field_simp [h1mq]
    -- `θ₂(q)²/2 = 2 √q E² L⁴`.
    have htheta2 : (thetaTwo q) ^ 2 / 2 = 2 * Real.sqrt q * Er ^ 2 * Lr ^ 4 := by
      rw [thetaTwo_product q hq0 hq1]
      have hqpow : (q ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Real.sqrt_eq_rpow]
        congr 1
        norm_num
      have h1 : (2 * q ^ ((1 : ℝ) / 4) * Er * Lr ^ 2) ^ 2
          = 4 * (q ^ ((1 : ℝ) / 4)) ^ 2 * Er ^ 2 * (Lr ^ 2) ^ 2 := by ring
      rw [h1, hqpow]
      ring
    -- `Z√x/2 = θ₂(q)²/2`.
    have hZval : ch18EllipticZ x * Real.sqrt x / 2 = 2 * Real.sqrt q * Er ^ 2 * Lr ^ 4 := by
      have hZth := ch18_nome_thetaThree x hx0 hx1
      have hk := ch18_sqrt_eq_thetaModulus x hx0 hx1
      have hth3ne : thetaThree q ^ 2 ≠ 0 := by
        have h := (theta_constants_pos q hq0 hq1).2.1
        exact pow_ne_zero 2 h.ne'
      rw [hZth, hk, thetaModulus]
      have hcancel : thetaThree q ^ 2 * (thetaTwo q ^ 2 / thetaThree q ^ 2) / 2
          = thetaTwo q ^ 2 / 2 := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hth3ne]
      rw [hcancel, htheta2]
    rw [hprod_final, hZval]
  -- The real summand identity.
  have hsummand_real : ∀ n : ℕ, 2 * Real.sqrt q * (-q) ^ n / (1 - q ^ (2 * n + 1))
      = (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) ^ 0 /
        Real.sinh (((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x / 2) := by
    intro n
    have hqpow : q ^ n = Real.exp (-(n : ℝ) * ch18EllipticY x) := by
      rw [hqdef, ← Real.exp_nat_mul]
      congr 1
      ring
    have hqpow2 : q ^ (2 * n + 1) = Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x)) := by
      rw [hqdef, ← Real.exp_nat_mul]
      congr 1
      ring
    have hsqrt : Real.sqrt q = Real.exp (-ch18EllipticY x / 2) := by
      rw [hqdef, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      ring
    have hexp_sum : Real.exp (-ch18EllipticY x / 2) * Real.exp (-(n : ℝ) * ch18EllipticY x)
        = Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x) / 2) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hnum : 2 * Real.exp (-ch18EllipticY x / 2) *
        ((-1 : ℝ) ^ n * Real.exp (-(n : ℝ) * ch18EllipticY x))
        = 2 * (-1 : ℝ) ^ n * Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x) / 2) := by
      linear_combination 2 * (-1 : ℝ) ^ n * hexp_sum
    have hexp_b : Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x))
        = (Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x) / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hexp_half : Real.exp (((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x / 2)
        = (Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x) / 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have hu : Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x) / 2) ≠ 0 := Real.exp_ne_zero _
    rw [neg_pow, hsqrt, hqpow, hqpow2, hnum, Real.sinh_eq, hexp_b, hexp_half]
    simp only [pow_zero, mul_one]
    field_simp [hu]
  -- The complex summand identity.
  have hsummand : ∀ n : ℕ,
      (Real.sqrt q : ℂ) / (1 - (q : ℂ)) *
        ((1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)) +
         (1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)))
      = ((((-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) ^ 0 /
          Real.sinh (((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x / 2)) : ℝ) : ℂ) := by
    intro n
    have hcomplex : (Real.sqrt q : ℂ) / (1 - (q : ℂ)) *
        ((1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)) +
         (1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)))
        = ((2 * Real.sqrt q * (-q) ^ n / (1 - q ^ (2 * n + 1)) : ℝ) : ℂ) := by
      push_cast
      field_simp [h1mq, hne2 n]
      ring_nf
    rw [hcomplex, hsummand_real n]
  -- Add the two halves, scale, and evaluate the product.
  have hboth : HasSum (fun n : ℕ =>
      (1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)) +
      (1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)))
      (RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveSeries (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ)) +
       RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeSeries (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ))) :=
    hpos.add hneg
  have hscale : HasSum (fun n : ℕ =>
      (Real.sqrt q : ℂ) / (1 - (q : ℂ)) *
        ((1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1)) +
         (1 - (q : ℂ)) * (-(q : ℂ)) ^ n / (1 - (q : ℂ) ^ (2 * n + 1))))
      ((Real.sqrt q : ℂ) / (1 - (q : ℂ)) *
        (RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveSeries (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ)) +
         RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeSeries (q : ℂ) ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) (-(q : ℂ)))) :=
    hboth.mul_left _
  rw [hpsi] at hscale
  rw [hprod] at hscale
  have hcomplex' : HasSum (fun n : ℕ => Complex.ofReal
      ((-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) ^ 0 /
        Real.sinh (((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x / 2)))
      (Complex.ofReal (ch18EllipticZ x * Real.sqrt x / 2)) :=
    hscale.congr_fun (fun n => (hsummand n).symm)
  have hreal := Complex.hasSum_ofReal.mp hcomplex'
  rw [show ch18EllipticZ x ^ 1 * 1 * Real.sqrt x / 2
      = ch18EllipticZ x * Real.sqrt x / 2 by ring]
  exact hreal

end RamanujanLostNotebook.PartI


