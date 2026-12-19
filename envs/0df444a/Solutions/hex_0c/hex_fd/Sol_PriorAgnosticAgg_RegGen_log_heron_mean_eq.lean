-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_log_heron_mean_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:39:57.938861+00:00
-- url     : https://prove2.me/submissions/2b957342-29c4-4824-8f93-90a2e32ddb41

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_6c.hex_aa.Thm_PriorAgnosticAgg_RegGen_negquad_arith_sandwich

universe u

namespace PriorAgnosticAgg
namespace LogMean

open Real

/-- `2u ≤ log(1+u) − log(1−u) ≤ 2u/(1−u²)` for `0 ≤ u < 1` -/
lemma artanh_bounds {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    2 * u ≤ log (1 + u) - log (1 - u) ∧ log (1 + u) - log (1 - u) ≤ 2 * u / (1 - u ^ 2) := by
  have habs : |u| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have hs := hasSum_log_sub_log_of_abs_lt_one habs
  have hterm : ∀ k : ℕ, 0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * u ^ (2 * k + 1) := fun k => by positivity
  constructor
  · have := le_hasSum hs 0 (fun k _ => hterm k)
    simpa using this
  · have hu2 : u ^ 2 < 1 := by nlinarith
    have hg := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ u ^ 2) hu2).mul_left (2 * u)
    have hle : ∀ k : ℕ, (2 : ℝ) * (1 / (2 * k + 1)) * u ^ (2 * k + 1) ≤ 2 * u * (u ^ 2) ^ k := by
      intro k
      have e : (2 * u * (u ^ 2) ^ k : ℝ) = 2 * 1 * u ^ (2 * k + 1) := by ring
      rw [e]
      have hk : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
      have hp : 0 ≤ u ^ (2 * k + 1) := by positivity
      nlinarith
    have := hasSum_le hle hs hg
    rw [div_eq_mul_inv]
    simpa [mul_comm, mul_left_comm, mul_assoc] using this

/-- for `0 < a < b`: `2(b−a)/(a+b) ≤ log b − log a ≤ (b²−a²)/(2ab)` -/
lemma log_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * (b - a) / (a + b) ≤ log b - log a ∧ log b - log a ≤ (b ^ 2 - a ^ 2) / (2 * a * b) := by
  have hb : 0 < b := ha.trans hab
  set u := (b - a) / (a + b) with hu
  have hab' : 0 < a + b := by linarith
  have u0 : 0 ≤ u := div_nonneg (by linarith) hab'.le
  have u1 : u < 1 := by rw [hu, div_lt_one hab']; linarith
  have e1 : 1 + u = 2 * b / (a + b) := by rw [hu]; field_simp; ring
  have e2 : 1 - u = 2 * a / (a + b) := by rw [hu]; field_simp; ring
  have elog : log (1 + u) - log (1 - u) = log b - log a := by
    rw [e1, e2, log_div (by positivity) hab'.ne', log_div (by positivity) hab'.ne',
      log_mul (by norm_num) hb.ne', log_mul (by norm_num) ha.ne']
    ring
  obtain ⟨l, r⟩ := artanh_bounds u0 u1
  rw [elog] at l r
  refine ⟨by rw [hu] at l; rw [mul_div_assoc]; exact l, ?_⟩
  have hu2 : 1 - u ^ 2 = 4 * a * b / (a + b) ^ 2 := by rw [hu]; field_simp; ring
  have e3 : 2 * u / (1 - u ^ 2) = (b ^ 2 - a ^ 2) / (2 * a * b) := by
    rw [hu2, hu, div_div_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  rw [e3] at r; exact r

/-- the logarithmic mean (value `a` on the diagonal, `0` on the axes) -/
noncomputable def logMean (a b : ℝ) : ℝ :=
  if a = b then a else if 0 < a ∧ 0 < b then (a - b) / (log a - log b) else 0

lemma logMean_symm (a b : ℝ) : logMean a b = logMean b a := by
  unfold logMean
  by_cases h : a = b
  · subst h; rfl
  · have h' : ¬ b = a := fun e => h e.symm
    simp only [h, h', if_false, and_comm]
    split_ifs
    · rw [← neg_div_neg_eq]; ring_nf
    · rfl

/-- harmonic ≤ logarithmic ≤ arithmetic, for `0 < a < b` -/
lemma logMean_bounds_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * a * b / (a + b) ≤ logMean a b ∧ logMean a b ≤ (a + b) / 2 := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨l, r⟩ := log_bounds ha hab
  have hne : ¬ a = b := hab.ne
  have hL : logMean a b = (b - a) / (log b - log a) := by
    unfold logMean; simp only [hne, if_false, ha, hb, and_self, if_true]
    rw [← neg_div_neg_eq]; ring_nf
  have hpos : 0 < log b - log a := by
    have : 0 < 2 * (b - a) / (a + b) := div_pos (by linarith) (by linarith)
    linarith
  rw [hL]
  constructor
  · rw [div_le_div_iff₀ (by linarith) hpos]
    have := mul_le_mul_of_nonneg_left r (by positivity : (0:ℝ) ≤ 2 * a * b)
    have e : 2 * a * b * ((b ^ 2 - a ^ 2) / (2 * a * b)) = (b - a) * (a + b) := by
      field_simp; ring
    rw [e] at this; linarith
  · rw [div_le_div_iff₀ hpos (by norm_num)]
    have := mul_le_mul_of_nonneg_left l (by linarith : (0:ℝ) ≤ a + b)
    have e : (a + b) * (2 * (b - a) / (a + b)) = 2 * (b - a) := by
      field_simp
    rw [e] at this; linarith

lemma env_le_harm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ 2 * a * b / (a + b) := by
  have hs : Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ 2 / (a + b) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (a - b)]
  calc a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ a * b * (2 / (a + b)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2 * a * b / (a + b) := by ring

lemma env_le_geo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ Real.sqrt (a * b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  rcases eq_or_lt_of_le hb with h' | h'
  · subst h'; simp
  have hab : 0 < a * b := mul_pos h h'
  have hs : Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ 1 / Real.sqrt (a * b) := by
    rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hab.le,
      div_le_div_iff₀ (by positivity) hab]
    nlinarith [sq_nonneg (a - b)]
  calc a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ a * b * (1 / Real.sqrt (a * b)) :=
        mul_le_mul_of_nonneg_left hs hab.le
    _ = Real.sqrt (a * b) := by
        have hq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 hab
        field_simp
        rw [Real.sq_sqrt hab.le]

lemma measurable_logMean : Measurable (Function.uncurry logMean) := by
  have h1 : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_diagonal
  have h2 : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hq : Measurable fun z : ℝ × ℝ => (z.1 - z.2) / (log z.1 - log z.2) := by fun_prop
  have : Function.uncurry logMean = fun z : ℝ × ℝ =>
      if z.1 = z.2 then z.1 else if 0 < z.1 ∧ 0 < z.2 then (z.1 - z.2) / (log z.1 - log z.2) else 0 := by
    funext z; rfl
  rw [this]
  exact Measurable.ite h1 measurable_fst (Measurable.ite h2 hq measurable_const)

end LogMean

/-- **The logarithmic and Heronian means are general-minimax.** -/
theorem RegGen_log_heron_mean_eq_aux :
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        if 0 < x₁ ∧ 0 < x₂ then (x₁ - x₂) / (Real.log x₁ - Real.log x₂) else 0)
      = ((1 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => (x₁ + Real.sqrt (x₁ * x₂) + x₂) / 3) = ((1 / 4 : ℝ) : EReal) := by
  constructor
  · refine RegGen_negquad_arith_sandwich (fun x₁ x₂ => LogMean.logMean x₁ x₂)
      LogMean.measurable_logMean ?_
    intro a ha b hb
    rcases lt_trichotomy a b with h | h | h
    · rcases eq_or_lt_of_le ha.1 with h0 | h0
      · subst h0
        have : LogMean.logMean 0 b = 0 := by
          unfold LogMean.logMean; simp [h.ne]
        rw [this]; simp; linarith [hb.1]
      · obtain ⟨l, r⟩ := LogMean.logMean_bounds_lt h0 h
        exact ⟨(LogMean.env_le_harm h0 (h0.trans h)).trans l, r⟩
    · subst h
      have : LogMean.logMean a a = a := by unfold LogMean.logMean; simp
      rw [this]
      refine ⟨?_, by linarith⟩
      rcases eq_or_lt_of_le ha.1 with h0 | h0
      · subst h0; simp
      · have := LogMean.env_le_geo ha.1 ha.1
        rwa [Real.sqrt_mul_self ha.1] at this
    · rw [LogMean.logMean_symm]
      rcases eq_or_lt_of_le hb.1 with h0 | h0
      · subst h0
        have : LogMean.logMean 0 a = 0 := by
          unfold LogMean.logMean; simp
        rw [this]; simp; linarith [ha.1]
      · obtain ⟨l, r⟩ := LogMean.logMean_bounds_lt h0 h
        refine ⟨?_, by linarith⟩
        have e := LogMean.env_le_harm h0 (h0.trans h)
        have e2 : a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) = b * a * Real.sqrt (2 / (b ^ 2 + a ^ 2)) := by
          rw [add_comm (a ^ 2)]; ring
        rw [e2]; exact e.trans l
  · refine RegGen_negquad_arith_sandwich _ ?_ ?_
    · have : Continuous (Function.uncurry fun x₁ x₂ : ℝ => (x₁ + Real.sqrt (x₁ * x₂) + x₂) / 3) := by
        unfold Function.uncurry; fun_prop
      exact this.measurable
    · intro a ha b hb
      have hg := LogMean.env_le_geo ha.1 hb.1
      have hgA : Real.sqrt (a * b) ≤ (a + b) / 2 := by
        rw [Real.sqrt_le_left (by linarith [ha.1, hb.1])]; nlinarith [sq_nonneg (a - b)]
      have hga : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
      have h1 : Real.sqrt (a * b) ≤ (a + Real.sqrt (a * b) + b) / 3 := by linarith
      exact ⟨hg.trans h1, by linarith⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        if 0 < x₁ ∧ 0 < x₂ then (x₁ - x₂) / (Real.log x₁ - Real.log x₂) else 0)
      = ((1 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => (x₁ + Real.sqrt (x₁ * x₂) + x₂) / 3) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_log_heron_mean_eq_aux.{u}
