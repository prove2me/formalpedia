-- Prove2me | solution 1 for BayesOptStop.Scheme.claim_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:23:05.604854+00:00
-- url     : https://prove2.me/submissions/cc292421-bdf0-4544-a45d-d2791553bf1a

import Mathlib
import Definitions.hex_fc.hex_5a.Def_BayesOptStop_Scheme_Improvement
import Theorems.hex_05.hex_7b.Thm_BayesOptStop_Scheme_claim_5
import Theorems.hex_60.hex_00.Thm_BayesOptStop_Scheme_claim_6

section
namespace BayesOptStop.Scheme.Dev.C7

variable (α₀ η κ : ℝ) (n j : ℕ)

lemma kappa_succ (k : ℕ) :
    kappaDown α₀ η κ n j (k + 1) =
      kappaDown α₀ η κ n j k /
        (2 * ((n : ℝ) *
          (⌈3 / (etaDown η (k + 1) ^ 2 * Gprod α₀ (j - k)) *
              Real.log (4 * n / kappaDown α₀ η κ n j k)⌉₊ : ℝ) + 1)) := rfl

lemma one_lt_log4 : (1 : ℝ) < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

lemma alpha_mem' (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (q : ℕ) : 0 < alphaSeq a q ∧ alphaSeq a q ≤ 1 := by
  induction q with
  | zero => exact ⟨h0, h1⟩
  | succ q ih =>
    obtain ⟨p0, p1⟩ := ih
    show 0 < 1 / (1 + Real.log (1 / alphaSeq a q)) ∧ 1 / (1 + Real.log (1 / alphaSeq a q)) ≤ 1
    have : 0 ≤ Real.log (1 / alphaSeq a q) := Real.log_nonneg (by rw [le_div_iff₀ p0]; linarith)
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

lemma eta_lt_one (hη1 : η < 1) (k : ℕ) : etaDown η k < 1 := by
  induction k with
  | zero => simpa [etaDown] using hη1
  | succ k ih =>
    have : 0 < (1 - etaDown η k) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    show 1 - (1 - etaDown η k) ^ ((1 : ℝ) / 3) < 1
    linarith

lemma ceil_le {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  linarith

/-- the one-step bound -/
lemma step (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1) (hη0 : 0 < η) (hη1 : η < 1) (hn : 1 ≤ n)
    (k : ℕ) (hk : k + 1 ≤ j) (κk : ℝ) (hκk : 0 < κk) (hκk1 : κk < 1) :
    let P := Real.log (4 * n / κk)
    let q := Real.log (24 * 9 ^ j * (n : ℝ) / (α₀ ^ 2 * η ^ 2))
    let B := (n : ℝ) * (⌈3 / (etaDown η (k + 1) ^ 2 * Gprod α₀ (j - k)) * P⌉₊ : ℝ) + 1
    0 < B ∧ Real.log (2 * B) ≤ P + q := by
  intro P q B
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hP : 1 < P := by
    refine lt_of_lt_of_le one_lt_log4 (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ hκk]; nlinarith
  have hlow : η / 3 ^ (k + 1) ≤ etaDown η (k + 1) := by
    simpa using (claim_6 η hη0 hη1 (k + 1)).1 1 (by simp)
  have hE0 : 0 < etaDown η (k + 1) := lt_of_lt_of_le (by positivity) hlow
  have hE1 : etaDown η (k + 1) < 1 := eta_lt_one η hη1 _
  have hG := (claim_5 α₀ hα0 hα1).1 (j - k) (by omega)
  have hGpos : 0 < Gprod α₀ (j - k) := by
    unfold Gprod; exact Finset.prod_pos fun q _ => (alpha_mem' α₀ hα0 hα1 q).1
  have hG1 : Gprod α₀ (j - k) ≤ 1 := by
    unfold Gprod; exact Finset.prod_le_one (fun q _ => (alpha_mem' α₀ hα0 hα1 q).1.le)
      (fun q _ => (alpha_mem' α₀ hα0 hα1 q).2)
  set E := etaDown η (k + 1) with hEdef
  set G := Gprod α₀ (j - k) with hGdef
  have hEG : 0 < E ^ 2 * G := by positivity
  have hx3 : 3 ≤ 3 / (E ^ 2 * G) := by
    rw [le_div_iff₀ hEG]
    have : E ^ 2 ≤ 1 := by nlinarith
    nlinarith
  set x := 3 / (E ^ 2 * G) * P with hxdef
  have hx1 : 1 ≤ x := by nlinarith
  have hI : (⌈x⌉₊ : ℝ) ≤ 2 * x := ceil_le hx1
  have hI1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have := Nat.le_ceil x
    linarith
  have hB0 : 0 < B := by positivity
  refine ⟨hB0, ?_⟩
  -- 2B ≤ 4 n I ≤ 8 n x = 24 n P / (E² G)
  have h2B : 2 * B ≤ 24 * n * P / (E ^ 2 * G) := by
    have : B ≤ 2 * (n * ⌈x⌉₊) := by
      show (n : ℝ) * ⌈x⌉₊ + 1 ≤ _
      nlinarith
    calc 2 * B ≤ 4 * (n * (⌈x⌉₊ : ℝ)) := by linarith
      _ ≤ 4 * (n * (2 * x)) := by gcongr
      _ = 24 * n * P / (E ^ 2 * G) := by rw [hxdef]; field_simp; ring
  -- 1/(E² G) ≤ 9^(k+1)/η² · 4^(j-k-1)/α₀²
  have hE2 : 1 / E ^ 2 ≤ 9 ^ (k + 1) / η ^ 2 := by
    have h3 : (0 : ℝ) < η / 3 ^ (k + 1) := by positivity
    calc 1 / E ^ 2 ≤ 1 / (η / 3 ^ (k + 1)) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h3.le hlow 2)
      _ = 9 ^ (k + 1) / η ^ 2 := by
          have : (9 : ℝ) ^ (k + 1) = (3 ^ (k + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [this, div_pow]; field_simp
  have h49 : (4 : ℝ) ^ (j - k - 1) ≤ 9 ^ (j - k - 1) := by gcongr; norm_num
  have hprod : 1 / (E ^ 2 * G) ≤ 9 ^ j / (α₀ ^ 2 * η ^ 2) := by
    have e1 : 1 / (E ^ 2 * G) = (1 / E ^ 2) * (1 / G) := by field_simp
    have e2 : (9 : ℝ) ^ j = 9 ^ (k + 1) * 9 ^ (j - k - 1) := by
      rw [← pow_add]; congr 1; omega
    calc 1 / (E ^ 2 * G) = (1 / E ^ 2) * (1 / G) := e1
      _ ≤ (9 ^ (k + 1) / η ^ 2) * (4 ^ (j - k - 1) / α₀ ^ 2) := by gcongr
      _ ≤ (9 ^ (k + 1) / η ^ 2) * (9 ^ (j - k - 1) / α₀ ^ 2) := by gcongr
      _ = 9 ^ j / (α₀ ^ 2 * η ^ 2) := by rw [e2]; field_simp
  have h2B' : 2 * B ≤ P * Real.exp q := by
    have hexp : Real.exp q = 24 * 9 ^ j * (n : ℝ) / (α₀ ^ 2 * η ^ 2) := by
      rw [Real.exp_log]; positivity
    calc 2 * B ≤ 24 * n * P / (E ^ 2 * G) := h2B
      _ = 24 * n * P * (1 / (E ^ 2 * G)) := by ring
      _ ≤ 24 * n * P * (9 ^ j / (α₀ ^ 2 * η ^ 2)) := by gcongr
      _ = P * Real.exp q := by rw [hexp]; ring
  have hPpos : 0 < P := by linarith
  calc Real.log (2 * B) ≤ Real.log (P * Real.exp q) := Real.log_le_log (by positivity) h2B'
    _ = Real.log P + q := by rw [Real.log_mul hPpos.ne' (Real.exp_pos q).ne', Real.log_exp]
    _ ≤ P + q := by linarith [Real.log_le_sub_one_of_pos hPpos]

lemma ind (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1) (hη0 : 0 < η) (hη1 : η < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ j) :
    0 < kappaDown α₀ η κ n j k ∧ kappaDown α₀ η κ n j k ≤ κ ∧
      Real.log (4 * n / kappaDown α₀ η κ n j k) +
          Real.log (24 * 9 ^ j * (n : ℝ) / (α₀ ^ 2 * η ^ 2)) ≤
        2 ^ k * (Real.log (4 * n / κ) + Real.log (24 * 9 ^ j * (n : ℝ) / (α₀ ^ 2 * η ^ 2))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  induction k with
  | zero => simp [kappaDown, hκ0]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih (by omega)
    have hs := step α₀ η n j hα0 hα1 hη0 hη1 hn k hk _ h0 (lt_of_le_of_lt h1 hκ1)
    simp only at hs
    obtain ⟨hB0, hB⟩ := hs
    rw [kappa_succ]
    set κk := kappaDown α₀ η κ n j k
    set P := Real.log (4 * n / κk)
    set q := Real.log (24 * 9 ^ j * (n : ℝ) / (α₀ ^ 2 * η ^ 2))
    set B := (n : ℝ) * (⌈3 / (etaDown η (k + 1) ^ 2 * Gprod α₀ (j - k)) * P⌉₊ : ℝ) + 1 with hBdef
    have hB1 : 1 ≤ B := by
      have : (0 : ℝ) ≤ (n : ℝ) * (⌈3 / (etaDown η (k + 1) ^ 2 * Gprod α₀ (j - k)) * P⌉₊ : ℝ) := by positivity
      linarith
    refine ⟨by positivity, ?_, ?_⟩
    · calc κk / (2 * B) ≤ κk := div_le_self h0.le (by linarith)
        _ ≤ κ := h1
    · have e : Real.log (4 * n / (κk / (2 * B))) = P + Real.log (2 * B) := by
        have : 4 * (n : ℝ) / (κk / (2 * B)) = (4 * n / κk) * (2 * B) := by field_simp
        rw [this, Real.log_mul (by positivity) (by positivity)]
      rw [e, pow_succ]
      have hP0 : 0 ≤ P := Real.log_nonneg (by rw [le_div_iff₀ h0]; nlinarith)
      nlinarith

end BayesOptStop.Scheme.Dev.C7

namespace BayesOptStop.Scheme

theorem chk_claim_7 (α₀ η κ : ℝ) (n j : ℕ) (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1) (hη0 : 0 < η)
    (hη1 : η < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hn : 1 ≤ n) :
    (∀ ℓ : ℕ, ℓ ≤ j → pLevel α₀ η κ n j ℓ ≤
        (2 : ℝ) ^ (j - ℓ) * Real.log (96 * 9 ^ j * (n : ℝ) ^ 2 / (α₀ ^ 2 * κ * η ^ 2))) ∧
      ∏ ℓ ∈ Finset.Icc 1 j, pLevel α₀ η κ n j ℓ ≤
        (2 : ℝ) ^ (j * (j - 1) / 2) *
          Real.log (96 * 9 ^ j * (n : ℝ) ^ 2 / (α₀ ^ 2 * κ * η ^ 2)) ^ j := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set q := Real.log (24 * 9 ^ j * (n : ℝ) / (α₀ ^ 2 * η ^ 2)) with hq
  have hq0 : 0 ≤ q := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have h9 : (1 : ℝ) ≤ 9 ^ j := one_le_pow₀ (by norm_num)
    have : α₀ ^ 2 ≤ 1 := by nlinarith
    have : η ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg α₀) (sq_nonneg η)]
  have hL : Real.log (96 * 9 ^ j * (n : ℝ) ^ 2 / (α₀ ^ 2 * κ * η ^ 2)) =
      Real.log (4 * n / κ) + q := by
    rw [hq, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp; ring
  rw [hL]
  have hP : ∀ ℓ, ℓ ≤ j → pLevel α₀ η κ n j ℓ ≤ (2 : ℝ) ^ (j - ℓ) * (Real.log (4 * n / κ) + q) := by
    intro ℓ hℓ
    obtain ⟨_, _, h⟩ := Dev.C7.ind α₀ η κ n j hα0 hα1 hη0 hη1 hκ0 hκ1 hn (j - ℓ) (by omega)
    unfold pLevel kappaLevel
    linarith
  have hL0 : 0 ≤ Real.log (4 * n / κ) + q := by
    have : 0 ≤ Real.log (4 * n / κ) := Real.log_nonneg (by rw [le_div_iff₀ hκ0]; nlinarith)
    linarith
  refine ⟨hP, ?_⟩
  have hpnn : ∀ ℓ, ℓ ≤ j → 0 ≤ pLevel α₀ η κ n j ℓ := by
    intro ℓ hℓ
    obtain ⟨h0, h1, _⟩ := Dev.C7.ind α₀ η κ n j hα0 hα1 hη0 hη1 hκ0 hκ1 hn (j - ℓ) (by omega)
    unfold pLevel kappaLevel
    apply Real.log_nonneg
    rw [le_div_iff₀ h0]
    nlinarith
  set L := Real.log (4 * n / κ) + q
  calc ∏ ℓ ∈ Finset.Icc 1 j, pLevel α₀ η κ n j ℓ ≤ ∏ ℓ ∈ Finset.Icc 1 j, ((2 : ℝ) ^ (j - ℓ) * L) :=
        Finset.prod_le_prod (fun ℓ hℓ => hpnn ℓ (Finset.mem_Icc.1 hℓ).2)
          (fun ℓ hℓ => hP ℓ (Finset.mem_Icc.1 hℓ).2)
    _ = ∏ k ∈ Finset.range j, ((2 : ℝ) ^ k * L) := by
        refine Finset.prod_nbij' (fun ℓ => j - ℓ) (fun k => j - k) ?_ ?_ ?_ ?_ ?_
        · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; simp only [Finset.mem_range]; omega
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; omega
        · intro k hk; simp only [Finset.mem_range] at hk; omega
        · intro ℓ hℓ; rfl
    _ = (2 : ℝ) ^ (j * (j - 1) / 2) * L ^ j := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id,
          Finset.prod_const, Finset.card_range]

end BayesOptStop.Scheme
end

theorem solution : type_of% @BayesOptStop.Scheme.chk_claim_7 := @BayesOptStop.Scheme.chk_claim_7
