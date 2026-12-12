-- Prove2me | solution 1 for PadicIntegralTails.double_denominator_cubic_tail
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T19:13:15.02271+00:00
-- url     : https://prove2.me/submissions/a4f2c8f1-bd9b-44b3-ad6f-a979b7fb2113

import Mathlib

open scoped BigOperators
open Filter Finset Topology

namespace PadicIntegralTails

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem four_mul_val_le {n : ℕ} (hp : 5 ≤ p) (hn : 0 < n) :
    4 * padicValNat p n + 1 ≤ n := by
  have hpow (a : ℕ) : 4 * a + 1 ≤ p ^ a := by
    induction a with
    | zero => simp
    | succ a ih =>
      calc
        4 * (a + 1) + 1 ≤ (4 * a + 1) * 5 := by omega
        _ ≤ (4 * a + 1) * p := Nat.mul_le_mul_left _ hp
        _ ≤ p ^ a * p := Nat.mul_le_mul_right _ ih
        _ = p ^ (a + 1) := (pow_succ p a).symm
  exact (hpow _).trans (Nat.le_of_dvd hn pow_padicValNat_dvd)

omit [Fact p.Prime] in
/-- For p ≥ 5, the two integer denominators together cost at most n−3
powers of p in degrees n ≥ 3, when the second index is below n. -/
private theorem val_add_le_sub_three {n k : ℕ} (hp : 5 ≤ p) (hn : 3 ≤ n) (hk : 0 < k)
    (hkn : k < n) :
    padicValNat p n + padicValNat p k ≤ n - 3 := by
  have hnv := four_mul_val_le hp (show 0 < n by omega)
  have hkv := four_mul_val_le hp hk
  omega

private theorem norm_p_pow_div_nat_mul_nat (n k : ℕ) (hn : n ≠ 0) (hk : k ≠ 0) :
    ‖(p : ℚ_[p]) ^ n / ((n : ℚ_[p]) * k)‖ =
      (p : ℝ) ^ (-(n : ℤ) + padicValNat p n + padicValNat p k) := by
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hn₀ : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hk₀ : (k : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [norm_div, norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hn₀,
    Padic.norm_eq_zpow_neg_valuation hk₀, Padic.valuation_natCast, Padic.valuation_natCast,
    ← zpow_add₀ hp₀, ← zpow_sub₀ hp₀]
  congr 1
  omega

private theorem norm_p_pow_div_two_integers_le {n k : ℕ} (hp : 5 ≤ p)
    (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) :
    ‖(p : ℚ_[p]) ^ n / ((n : ℚ_[p]) * k)‖ ≤ (p : ℝ) ^ (-3 : ℤ) := by
  rw [norm_p_pow_div_nat_mul_nat n k (by omega) hk.ne']
  have h := val_add_le_sub_three hp hn hk hkn
  apply zpow_le_zpow_right₀ (show 1 ≤ (p : ℝ) by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  omega

private theorem norm_p_pow_div_integer_le {n : ℕ} (hp : 5 ≤ p) (hn : 3 ≤ n) :
    ‖(p : ℚ_[p]) ^ n / (n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-3 : ℤ) := by
  simpa using norm_p_pow_div_two_integers_le (k := 1) hp hn Nat.one_pos (by omega)


private theorem norm_denominator_le_geometric {n k : ℕ} (hp : 5 ≤ p)
    (hn : 0 < n) (hk : 0 < k) (hkn : k < n) :
    ‖(p : ℚ_[p]) ^ n / ((n : ℚ_[p]) * k)‖ ≤ ((p : ℝ)⁻¹) ^ (n / 2) := by
  rw [norm_p_pow_div_nat_mul_nat n k hn.ne' hk.ne']
  have hnv := four_mul_val_le hp hn
  have hkv := four_mul_val_le hp hk
  have hpow : ((p : ℝ)⁻¹) ^ (n / 2) = (p : ℝ) ^ (-((n / 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hpow]
  apply zpow_le_zpow_right₀ (show 1 ≤ (p : ℝ) by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  omega

/-- A degree-n coefficient with one outside and one inside integration denominator. -/
private noncomputable def coefficient (a : ℕ → ℕ → ℚ_[p]) (n : ℕ) : ℚ_[p] :=
  ∑ k ∈ Ico 1 n, a n k * ((p : ℚ_[p]) ^ n / ((n : ℚ_[p]) * k))

private theorem norm_coefficient_le (a : ℕ → ℕ → ℚ_[p]) (ha : ∀ n k, ‖a n k‖ ≤ 1)
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hden : ∀ k, 0 < k → k < n → ‖(p : ℚ_[p]) ^ n / ((n : ℚ_[p]) * k)‖ ≤ C) :
    ‖coefficient a n‖ ≤ C := by
  unfold coefficient
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC
  intro k hk
  obtain ⟨hk₁, hkn⟩ := mem_Ico.mp hk
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha n k)).trans (hden k hk₁ hkn)

/-- The sum of degrees at least three in the double-denominator series converges
on the closed unit disk and has norm at most p⁻³. -/
private theorem summable_cubic_tail (hp : 5 ≤ p) (a : ℕ → ℕ → ℚ_[p])
    (ha : ∀ n k, ‖a n k‖ ≤ 1) (t : ℚ_[p]) (ht : ‖t‖ ≤ 1) :
    let term : ℕ → ℚ_[p] := fun n => coefficient a (n + 3) * t ^ (n + 3)
    Summable term ∧ ‖∑' n, term n‖ ≤ (p : ℝ) ^ (-3 : ℤ) := by
  let term : ℕ → ℚ_[p] := fun n => coefficient a (n + 3) * t ^ (n + 3)
  have hterm (n : ℕ) : ‖term n‖ ≤ ‖coefficient a (n + 3)‖ := by
    rw [show term n = coefficient a (n + 3) * t ^ (n + 3) from rfl, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  have hpR : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have he : Tendsto (fun n : ℕ => (n + 3) / 2) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (2 * b)] with n hn
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hG : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ ((n + 3) / 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hpR)).comp he
  have hT : Tendsto term atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hterm n).trans ?_) hG
    exact norm_coefficient_le a ha (n + 3) (by positivity)
      (fun _ hk hkn => norm_denominator_le_geometric hp (by omega) hk hkn)
  have hs : Summable term :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (by simpa only [Nat.cofinite_eq_atTop] using hT)
  refine ⟨hs, le_of_tendsto' ((continuous_norm.tendsto _).comp hs.hasSum.tendsto_sum_nat) ?_⟩
  intro N
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro n _
  exact (hterm n).trans <| norm_coefficient_le a ha (n + 3) (by positivity)
    (fun _ hk hkn => norm_p_pow_div_two_integers_le hp (by omega) hk hkn)

private theorem double_denominator_cubic_tail (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a : ℕ → ℕ → ℚ_[p])
    (ha : ∀ n k, ‖a n k‖ ≤ 1) (t : ℚ_[p]) (ht : ‖t‖ ≤ 1) :
    let term : ℕ → ℚ_[p] := fun n =>
      (∑ k ∈ Ico 1 (n + 3), a (n + 3) k *
        ((p : ℚ_[p]) ^ (n + 3) / (((n + 3 : ℕ) : ℚ_[p]) * k))) * t ^ (n + 3)
    Summable term ∧ ‖∑' n, term n‖ ≤ (p : ℝ) ^ (-3 : ℤ) :=
  summable_cubic_tail (p := p) hp a ha t ht

end PadicIntegralTails

theorem solution (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a : ℕ → ℕ → ℚ_[p])
    (ha : ∀ n k, ‖a n k‖ ≤ 1) (t : ℚ_[p]) (ht : ‖t‖ ≤ 1) :
    let term : ℕ → ℚ_[p] := fun n =>
      (∑ k ∈ Ico 1 (n + 3), a (n + 3) k *
        ((p : ℚ_[p]) ^ (n + 3) / (((n + 3 : ℕ) : ℚ_[p]) * k))) * t ^ (n + 3)
    Summable term ∧ ‖∑' n, term n‖ ≤ (p : ℝ) ^ (-3 : ℤ) :=
  PadicIntegralTails.double_denominator_cubic_tail p hp a ha t ht
