-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.truncated_laplace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:14:03.468137+00:00
-- url     : https://prove2.me/submissions/513141f5-487f-42b2-afe5-3269e7b4351a

import Mathlib
import Definitions.hex_a3.hex_d2.Def_BrickworkPorterThomas_Convergence_Densities
open MeasureTheory BrickworkPorterThomas.Convergence Finset
namespace BPTTrLap
lemma tail_le (a t : ℝ) (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    Real.exp (t * a) - ∑ m ∈ range n, (t * a) ^ m / (m.factorial : ℝ) ≤
      t ^ n * (Real.exp a - ∑ m ∈ range n, a ^ m / (m.factorial : ℝ)) := by
  have hexp : ∀ y : ℝ, Real.exp y = ∑' m, y ^ m / (m.factorial : ℝ) := by
    intro y; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have key : ∀ y : ℝ, Real.exp y - ∑ m ∈ range n, y ^ m / (m.factorial : ℝ) =
      ∑' m, y ^ (m + n) / ((m + n).factorial : ℝ) := by
    intro y
    rw [hexp, ← (Real.summable_pow_div_factorial y).sum_add_tsum_nat_add n]; ring
  rw [key, key, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun m => ?_)
    ((summable_nat_add_iff n).mpr (Real.summable_pow_div_factorial _))
    (((summable_nat_add_iff n).mpr (Real.summable_pow_div_factorial a)).mul_left _)
  rw [mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht0 ht1 (by omega)) (by positivity)
lemma int_mul (f : ℝ → ℝ) (hf : Integrable f) (hs : SupportedInUnit f) (h : ℝ → ℂ)
    (hm : AEStronglyMeasurable h volume) (C : ℝ) (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖h x‖ ≤ C) :
    Integrable (fun x => (f x : ℂ) * h x) := by
  have heq : (fun x => (f x : ℂ) * h x) =
      fun x => (Set.Icc (0 : ℝ) 1).indicator h x * (f x : ℂ) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [Set.indicator_of_mem hx, mul_comm]
    · simp [Set.indicator_of_notMem hx, hs x hx]
  rw [heq]
  refine Integrable.bdd_mul (c := max C 0) hf.ofReal (hm.indicator measurableSet_Icc) ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx]; exact (hC x hx).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact le_max_right _ _
lemma int_pow (f : ℝ → ℝ) (hf : Integrable f) (hs : SupportedInUnit f) (m : ℕ) :
    Integrable (fun x => x ^ m * f x) := by
  have heq : (fun x => x ^ m * f x) =
      fun x => (Set.Icc (0 : ℝ) 1).indicator (fun x => x ^ m) x * f x := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hs x hx]
  rw [heq]
  refine Integrable.bdd_mul (c := 1) hf
    ((by fun_prop : Measurable fun x : ℝ => x ^ m).indicator measurableSet_Icc).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  · rw [Set.indicator_of_notMem hx, norm_zero]; norm_num
lemma fact_bound (k : ℕ) (hk : 5 ≤ k) : k.factorial * 3125 ≤ 120 * k ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    have h1 : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    calc (k + 1) * k.factorial * 3125 = (k + 1) * (k.factorial * 3125) := by ring
      _ ≤ (k + 1) * (120 * k ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 1) * (120 * (k + 1) ^ k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = 120 * (k + 1) ^ (k + 1) := by ring
lemma q_le : Real.exp (1 / 4) ≤ 1.285 := by
  by_contra h
  push_neg at h
  have h4 : (1.285 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h4
  norm_num at h4
  have := Real.exp_one_lt_d9
  linarith
lemma numeric (k : ℕ) (hk : 2 ≤ k) :
    Real.exp (1 / 4) * ((2 : ℝ) ^ k)⁻¹ +
        Real.exp (1 / 4) ^ k * (2 * (k.factorial : ℝ) + 1) / (2 * (k : ℝ)) ^ k ≤
      (93 / 100 : ℝ) ^ k := by
  have hq := q_le
  have hq0 : 0 ≤ Real.exp (1 / 4) := (Real.exp_pos _).le
  set q := Real.exp (1 / 4)
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with h | h | h | h
  · subst h; norm_num [Nat.factorial]
    have : q ^ 2 ≤ 1.285 ^ 2 := pow_le_pow_left₀ hq0 hq 2
    nlinarith
  · subst h; norm_num [Nat.factorial]
    have : q ^ 3 ≤ 1.285 ^ 3 := pow_le_pow_left₀ hq0 hq 3
    nlinarith
  · subst h; norm_num [Nat.factorial]
    have : q ^ 4 ≤ 1.285 ^ 4 := pow_le_pow_left₀ hq0 hq 4
    nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    have hfb : ((j + 5).factorial : ℝ) * 3125 ≤ 120 * ((j + 5 : ℕ) : ℝ) ^ (j + 5) := by
      exact_mod_cast fact_bound (j + 5) (by omega)
    have hK : (3125 : ℝ) ≤ ((j + 5 : ℕ) : ℝ) ^ (j + 5) := by
      have h5 : (5 : ℝ) ≤ ((j + 5 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      have h1 : (5 : ℝ) ^ 5 ≤ ((j + 5 : ℕ) : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) h5 5
      have h2 : ((j + 5 : ℕ) : ℝ) ^ 5 ≤ ((j + 5 : ℕ) : ℝ) ^ (j + 5) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have hKpos : (0 : ℝ) < ((j + 5 : ℕ) : ℝ) ^ (j + 5) := by positivity
    have hratio : (2 * ((j + 5).factorial : ℝ) + 1) / ((j + 5 : ℕ) : ℝ) ^ (j + 5) ≤ 78 / 1000 := by
      rw [div_le_iff₀ hKpos]; nlinarith
    have h2 : (2 * ((j + 5 : ℕ) : ℝ)) ^ (j + 5) = 2 ^ (j + 5) * ((j + 5 : ℕ) : ℝ) ^ (j + 5) := by
      rw [mul_pow]
    have hterm2 : q ^ (j + 5) * (2 * ((j + 5).factorial : ℝ) + 1) / (2 * ((j + 5 : ℕ) : ℝ)) ^ (j + 5)
        ≤ 78 / 1000 * (q / 2) ^ (j + 5) := by
      rw [h2, div_pow, mul_comm (78 / 1000 : ℝ)]
      rw [show q ^ (j + 5) * (2 * ((j + 5).factorial : ℝ) + 1) /
          (2 ^ (j + 5) * ((j + 5 : ℕ) : ℝ) ^ (j + 5)) =
          q ^ (j + 5) / 2 ^ (j + 5) *
            ((2 * ((j + 5).factorial : ℝ) + 1) / ((j + 5 : ℕ) : ℝ) ^ (j + 5)) by
        field_simp]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    have hq2 : q / 2 ≤ 93 / 100 := by linarith
    have hq2' : q / 2 ≤ 6425 / 10000 := by linarith
    have hA : (q / 2) ^ (j + 5) ≤ (6425 / 10000 : ℝ) ^ 5 * (93 / 100) ^ j := by
      rw [pow_add, mul_comm ((6425 / 10000 : ℝ) ^ 5)]
      exact mul_le_mul (pow_le_pow_left₀ (by linarith) hq2 j)
        (pow_le_pow_left₀ (by linarith) hq2' 5) (pow_nonneg (by linarith) 5) (by positivity)
    have hB : ((2 : ℝ) ^ (j + 5))⁻¹ ≤ (1 / 2 : ℝ) ^ 5 * (93 / 100) ^ j := by
      rw [← inv_pow, pow_add, mul_comm ((1 / 2 : ℝ) ^ 5)]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by norm_num)
        (by positivity) (by positivity)
    have hC : (93 / 100 : ℝ) ^ (j + 5) = (93 / 100) ^ 5 * (93 / 100) ^ j := by
      rw [pow_add, mul_comm]
    have hpj : (0 : ℝ) ≤ (93 / 100) ^ j := by positivity
    have e1 : q * ((2 : ℝ) ^ (j + 5))⁻¹ ≤ 1.285 * ((1 / 2 : ℝ) ^ 5 * (93 / 100) ^ j) :=
      mul_le_mul hq hB (by positivity) (by norm_num)
    rw [hC]
    nlinarith
end BPTTrLap
open BPTTrLap in
theorem solution : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (f g : ℝ → ℝ) (k : ℕ) (d ε : ℝ),
      IsDensity f → IsDensity g → SupportedInUnit f → SupportedInUnit g →
      (∀ j ≤ k, |moment f j - moment g j| ≤ ε) →
      (∀ j ≤ k, moment f j ≤ (j.factorial : ℝ) / d ^ j) →
      0 < ε → ε ≤ (d ^ k)⁻¹ → 2 ≤ d → 2 ≤ k →
      ∀ s : ℂ, ‖s‖ ≤ d / 8 →
        ‖truncLaplace f g (2 * k / d) s‖ ≤ (2 : ℝ) ^ (-(c₀ * k)) := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro f g k d ε hf hg hsf hsg hmom hmf hε hεd hd hk s hs
  have hd0 : 0 < d := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set L : ℝ := 2 * k / d with hL
  have hL0 : 0 < L := by positivity
  set A : ℝ := ‖s‖ * L with hA
  have hA0 : 0 ≤ A := by positivity
  have hAk : A ≤ k / 4 := by
    rw [hA, hL]
    calc ‖s‖ * (2 * k / d) ≤ d / 8 * (2 * k / d) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = k / 4 := by field_simp; ring
  set P : ℝ → ℂ := fun x => ∑ m ∈ range (k + 1), (-(s * (x : ℂ))) ^ m / (m.factorial : ℂ)
  set E : ℝ → ℂ := fun x => if x ≤ L then Complex.exp (-(s * (x : ℂ))) else 0
  have hz : ∀ x : ℝ, 0 ≤ x → ‖-(s * (x : ℂ))‖ = x / L * A := by
    intro x hx
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, hA]
    field_simp
  have hphi : ∀ x : ℝ, 0 ≤ x → ‖E x - P x‖ ≤ Real.exp A * (x / L) ^ k := by
    intro x hx
    have ht0 : 0 ≤ x / L := div_nonneg hx hL0.le
    by_cases hxL : x ≤ L
    · have ht1 : x / L ≤ 1 := (div_le_one hL0).mpr hxL
      simp only [E, P, if_pos hxL]
      have h1 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-(s * (x : ℂ))) (k + 1)
      rw [hz x hx] at h1
      have h2 := tail_le A (x / L) hA0 ht0 ht1 (k + 1)
      have hS : 0 ≤ ∑ m ∈ range (k + 1), A ^ m / (m.factorial : ℝ) :=
        sum_nonneg fun m _ => by positivity
      have h3 : (x / L) ^ (k + 1) ≤ (x / L) ^ k := pow_le_pow_of_le_one ht0 ht1 (by omega)
      have h4 : Real.exp A - ∑ m ∈ range (k + 1), A ^ m / (m.factorial : ℝ) ≤ Real.exp A := by
        linarith
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ ≤ (x / L) ^ k * Real.exp A :=
          mul_le_mul h3 h4 (by linarith [Real.sum_le_exp_of_nonneg hA0 (k + 1)]) (by positivity)
        _ = _ := mul_comm _ _
    · push_neg at hxL
      have ht1 : 1 ≤ x / L := (one_le_div hL0).mpr hxL.le
      simp only [E, P, if_neg (not_le.mpr hxL), zero_sub, norm_neg]
      calc ‖∑ m ∈ range (k + 1), (-(s * (x : ℂ))) ^ m / (m.factorial : ℂ)‖
          ≤ ∑ m ∈ range (k + 1), ‖(-(s * (x : ℂ))) ^ m / (m.factorial : ℂ)‖ := norm_sum_le _ _
        _ = ∑ m ∈ range (k + 1), (x / L * A) ^ m / (m.factorial : ℝ) := by
          refine sum_congr rfl fun m _ => ?_
          rw [norm_div, norm_pow, hz x hx, Complex.norm_natCast]
        _ ≤ ∑ m ∈ range (k + 1), (x / L) ^ k * (A ^ m / (m.factorial : ℝ)) := by
          refine sum_le_sum fun m hm => ?_
          rw [mul_pow, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ ht1 (by simpa [Nat.lt_succ_iff] using hm)) (by positivity)
        _ = (x / L) ^ k * ∑ m ∈ range (k + 1), A ^ m / (m.factorial : ℝ) := by rw [mul_sum]
        _ ≤ (x / L) ^ k * Real.exp A :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hA0 _) (by positivity)
        _ = _ := mul_comm _ _
  set D : ℝ → ℂ := fun x => ((f x - g x : ℝ) : ℂ)
  have hfg : Integrable (fun x => f x - g x) := hf.2.2.1.sub hg.2.2.1
  have hsfg : SupportedInUnit (fun x => f x - g x) := fun x hx => by simp [hsf x hx, hsg x hx]
  have hD0 : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → D x = 0 := fun x hx => by simp [D, hsf x hx, hsg x hx]
  have hH : truncLaplace f g L s = ∫ x, D x * E x := by
    unfold truncLaplace
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    congr 1; funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · by_cases hxL : x ≤ L
      · rw [Set.indicator_of_mem (show x ∈ Set.Ioc (-L) L from ⟨by linarith [hx.1], hxL⟩)]; simp [D, E, if_pos hxL]
      · rw [Set.indicator_of_notMem (fun h => hxL h.2)]; simp [E, if_neg hxL]
    · rw [hD0 x hx, zero_mul]
      by_cases hxI : x ∈ Set.Ioc (-L) L
      · rw [Set.indicator_of_mem hxI]; simp [hsf x hx, hsg x hx]
      · rw [Set.indicator_of_notMem hxI]
  have hPc : Continuous P := by fun_prop
  obtain ⟨CP, hCP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hPc.continuousOn
  have hEm : Measurable E := Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
  have hintP : Integrable (fun x => D x * P x) :=
    int_mul _ hfg hsfg P hPc.aestronglyMeasurable CP hCP
  have hintR : Integrable (fun x => D x * (E x - P x)) := by
    refine int_mul _ hfg hsfg (fun x => E x - P x)
      (hEm.sub hPc.measurable).aestronglyMeasurable (Real.exp A * (1 / L) ^ k) ?_
    intro x hx
    refine (hphi x hx.1).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hx.1 hL0.le)
      (div_le_div_of_nonneg_right hx.2 hL0.le) k) (Real.exp_pos _).le
  have hsplit : ∫ x, D x * E x = (∫ x, D x * P x) + ∫ x, D x * (E x - P x) := by
    calc ∫ x, D x * E x = ∫ x, (D x * P x + D x * (E x - P x)) := by
          congr 1; funext x; ring
      _ = _ := integral_add hintP hintR
  have hpoly : ∫ x, D x * P x =
      ∑ m ∈ range (k + 1), ((-s) ^ m / (m.factorial : ℂ)) *
        ((moment f m - moment g m : ℝ) : ℂ) := by
    have heq : (fun x => D x * P x) = fun x => ∑ m ∈ range (k + 1),
        ((-s) ^ m / (m.factorial : ℂ)) * (((x ^ m * f x - x ^ m * g x : ℝ)) : ℂ) := by
      funext x; simp only [D, P, mul_sum]; refine sum_congr rfl fun m _ => ?_
      push_cast; ring
    rw [heq, integral_finset_sum]
    · refine sum_congr rfl fun m _ => ?_
      rw [integral_const_mul, integral_complex_ofReal, integral_sub (int_pow f hf.2.2.1 hsf m)
        (int_pow g hg.2.2.1 hsg m)]
      rfl
    · intro m _
      exact (((int_pow f hf.2.2.1 hsf m).sub (int_pow g hg.2.2.1 hsg m)).ofReal).const_mul _
  have hT1 : ‖∫ x, D x * P x‖ ≤ Real.exp (1 / 4) * ((2 : ℝ) ^ k)⁻¹ := by
    rw [hpoly]
    have hterm : ∀ m ∈ range (k + 1), ‖((-s) ^ m / (m.factorial : ℂ)) *
        ((moment f m - moment g m : ℝ) : ℂ)‖ ≤ (1 / 4 : ℝ) ^ m / (m.factorial : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
      intro m hm
      have hmk : m ≤ k := by simpa [Nat.lt_succ_iff] using hm
      rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 := hmom m hmk
      have hse : ‖s‖ ^ m * ε ≤ (1 / 4 : ℝ) ^ m * ((2 : ℝ) ^ k)⁻¹ := by
        obtain ⟨r, hr⟩ : ∃ r, k = m + r := ⟨k - m, by omega⟩
        rw [hr] at hεd ⊢
        calc ‖s‖ ^ m * ε ≤ (d / 8) ^ m * (d ^ (m + r))⁻¹ :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs m) hεd hε.le (by positivity)
          _ = (1 / 8 : ℝ) ^ m * (d ^ r)⁻¹ := by
              rw [pow_add, div_pow]; field_simp
              rw [← mul_pow]; norm_num
          _ ≤ (1 / 8 : ℝ) ^ m * ((2 : ℝ) ^ r)⁻¹ := by
              gcongr
          _ = (1 / 4 : ℝ) ^ m * ((2 : ℝ) ^ (m + r))⁻¹ := by
              rw [pow_add]; field_simp
              rw [← mul_pow]; norm_num
      have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      calc ‖s‖ ^ m / (m.factorial : ℝ) * |moment f m - moment g m|
          ≤ ‖s‖ ^ m / (m.factorial : ℝ) * ε := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (‖s‖ ^ m * ε) / (m.factorial : ℝ) := by ring
        _ ≤ ((1 / 4 : ℝ) ^ m * ((2 : ℝ) ^ k)⁻¹) / (m.factorial : ℝ) := by gcongr
        _ = _ := by ring
    calc _ ≤ _ := norm_sum_le _ _
      _ ≤ _ := sum_le_sum hterm
      _ = (∑ m ∈ range (k + 1), (1 / 4 : ℝ) ^ m / (m.factorial : ℝ)) * ((2 : ℝ) ^ k)⁻¹ := by
          rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by norm_num) _)
          (by positivity)
  have hbound_int : Integrable (fun x => Real.exp A * (L ^ k)⁻¹ * (x ^ k * f x + x ^ k * g x)) :=
    ((int_pow f hf.2.2.1 hsf k).add (int_pow g hg.2.2.1 hsg k)).const_mul _
  have hT2 : ‖∫ x, D x * (E x - P x)‖ ≤
      Real.exp (1 / 4) ^ k * (2 * (k.factorial : ℝ) + 1) / (2 * (k : ℝ)) ^ k := by
    refine (norm_integral_le_of_norm_le hbound_int (Filter.Eventually.of_forall fun x => ?_)).trans ?_
    · by_cases hx0 : 0 ≤ x
      · rw [norm_mul]
        have hDx : ‖D x‖ ≤ f x + g x := by
          simp only [D, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_le]; constructor <;> linarith [hf.2.1 x, hg.2.1 x]
        calc ‖D x‖ * ‖E x - P x‖ ≤ (f x + g x) * (Real.exp A * (x / L) ^ k) :=
              mul_le_mul hDx (hphi x hx0) (norm_nonneg _) (by linarith [hf.2.1 x, hg.2.1 x])
          _ = _ := by rw [div_pow]; ring
      · have hx : x ∉ Set.Icc (0 : ℝ) 1 := fun h => hx0 h.1
        rw [hD0 x hx, hsf x hx, hsg x hx]; simp
    · rw [integral_const_mul, integral_add (int_pow f hf.2.2.1 hsf k) (int_pow g hg.2.2.1 hsg k)]
      have hmf' := hmf k le_rfl
      have hmg : moment g k ≤ moment f k + ε := by
        have := hmom k le_rfl; rw [abs_le] at this; linarith
      change Real.exp A * (L ^ k)⁻¹ * (moment f k + moment g k) ≤ _
      have hsum : moment f k + moment g k ≤ (2 * (k.factorial : ℝ) + 1) / d ^ k := by
        have : (2 * (k.factorial : ℝ) + 1) / d ^ k = 2 * ((k.factorial : ℝ) / d ^ k) + (d ^ k)⁻¹ := by
          field_simp
        rw [this]; linarith
      have hexpA : Real.exp A ≤ Real.exp (1 / 4) ^ k := by
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; linarith
      have hLd : (L ^ k)⁻¹ * ((2 * (k.factorial : ℝ) + 1) / d ^ k) =
          (2 * (k.factorial : ℝ) + 1) / (2 * (k : ℝ)) ^ k := by
        rw [hL, div_pow]; field_simp
      calc Real.exp A * (L ^ k)⁻¹ * (moment f k + moment g k)
          ≤ Real.exp A * (L ^ k)⁻¹ * ((2 * (k.factorial : ℝ) + 1) / d ^ k) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ Real.exp (1 / 4) ^ k * (L ^ k)⁻¹ * ((2 * (k.factorial : ℝ) + 1) / d ^ k) := by
            gcongr
        _ = _ := by rw [mul_assoc, hLd]; ring
  have hfinal : (93 / 100 : ℝ) ^ k ≤ (2 : ℝ) ^ (-(1 / 10 * (k : ℝ))) := by
    have h1 : (2 : ℝ) ^ (-(1 / 10 * (k : ℝ))) = ((2 : ℝ)⁻¹ ^ ((10 : ℕ) : ℝ)⁻¹) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      congr 1; push_cast; ring
    rw [h1]
    apply pow_le_pow_left₀ (by norm_num)
    have h2 : (93 / 100 : ℝ) = ((93 / 100 : ℝ) ^ (10 : ℕ)) ^ ((10 : ℕ) : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    rw [h2]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
  rw [hH, hsplit]
  calc _ ≤ ‖∫ x, D x * P x‖ + ‖∫ x, D x * (E x - P x)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hT1 hT2
    _ ≤ _ := numeric k hk
    _ ≤ _ := hfinal
