-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_extremized_pool_classification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:52:26.219039+00:00
-- url     : https://prove2.me/submissions/3ef9a08c-04f2-4a88-9301-c48d7c0a3716

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_54.hex_5e.Thm_PriorAgnosticAgg_RegGen_extremized_pool
import Theorems.hex_0a.hex_c0.Thm_PriorAgnosticAgg_RegGen_antiextremized_pool
import Theorems.hex_4a.hex_ed.Thm_PriorAgnosticAgg_RegGen_extremized_pool_two

universe u

namespace PriorAgnosticAgg

namespace ExtThr

noncomputable def T (k A : ℝ) : ℝ := A ^ k / (A ^ k + (1 - A) ^ k)

lemma T_big (k : ℝ) (hk : 2 < k) :
    1 / 2 + 2 * ((k - 2) / (8 * (k + 1))) < T k (1 / 2 + (k - 2) / (8 * (k + 1))) := by
  set ε := (k - 2) / (8 * (k + 1)) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hε1 : ε < 1 / 8 := by rw [hε, div_lt_iff₀ (by linarith)]; linarith
  have hεk : ε * (4 * k + 4) = (k - 2) / 2 := by rw [hε]; field_simp; ring
  set x := 1 / 2 + ε with hx
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1 - x := by linarith
  set q := x / (1 - x) with hq
  have hq0 : 0 < q := div_pos hx0 h1x
  set r := (1 + 4 * ε) / (1 - 4 * ε) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hlq : 1 - q⁻¹ ≤ Real.log q := Real.one_sub_inv_le_log_of_pos hq0
  have hlr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
  have e1 : 1 - q⁻¹ = 4 * ε / (1 + 2 * ε) := by
    rw [hq, inv_div, hx]; field_simp; ring
  have h4 : (1 - 4 * ε) ≠ 0 := (by linarith : (0:ℝ) < 1 - 4 * ε).ne'
  have e2 : r - 1 = 8 * ε / (1 - 4 * ε) := by
    rw [hr, div_sub_one h4]; ring
  have hcmp : 8 * ε / (1 - 4 * ε) < k * (4 * ε / (1 + 2 * ε)) := by
    rw [show k * (4 * ε / (1 + 2 * ε)) = 4 * k * ε / (1 + 2 * ε) by ring,
      div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlog : Real.log r < Real.log q * k := by
    have : 0 ≤ k := by linarith
    nlinarith
  set Q := q ^ k with hQdef
  have hQ : r < Q := by
    rw [hQdef, Real.rpow_def_of_pos hq0]
    calc r = Real.exp (Real.log r) := (Real.exp_log hr0).symm
      _ < Real.exp (Real.log q * k) := Real.exp_lt_exp.2 hlog
  have hv : 0 < (1 - x) ^ k := Real.rpow_pos_of_pos h1x k
  have hxk : x ^ k = Q * (1 - x) ^ k := by
    rw [hQdef, hq, Real.div_rpow hx0.le h1x.le]; field_simp
  have hTQ : T k x = Q / (Q + 1) := by
    unfold T; rw [hxk]; field_simp
  have hQ0 : 0 < Q := lt_trans hr0 hQ
  have hrr : r * (1 - 4 * ε) = 1 + 4 * ε := by rw [hr]; exact div_mul_cancel₀ _ h4
  rw [hTQ, lt_div_iff₀ (by linarith)]
  nlinarith

lemma fails_gt_two (k : ℝ) (hk : 2 < k) (f : ℝ → ℝ → ℝ) (hf : ∀ a b, f a b = T k ((a + b) / 2)) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} f := by
  set ε := (k - 2) / (8 * (k + 1)) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hε1 : ε < 1 / 8 := by rw [hε, div_lt_iff₀ (by linarith)]; linarith
  have hT := T_big k hk
  rw [← hε] at hT
  have e : f (1 / 2 + ε) (1 / 2 + ε) = T k (1 / 2 + ε) := by
    rw [hf, show (1 / 2 + ε + (1 / 2 + ε)) / 2 = 1 / 2 + ε by ring]
  have h := (RegGen_ge_diag.{u} f (1 / 2 + ε) ⟨by linarith, by linarith⟩).2
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) h
  rw [e]
  have hd : ε < T k (1 / 2 + ε) - (1 / 2 + ε) := by linarith
  nlinarith

end ExtThr

/-- **Classification of minimax extremization exponents.** For the extremized pool
`t_k(x₁,x₂) = A^k / (A^k + (1-A)^k)` with `A = (x₁+x₂)/2`: `t_k` is general-minimax for
`k ∈ [3/5, 8/5]` and for `k = 2`, and is not general-minimax for any `k > 2`. -/
theorem RegGen_extremized_pool_classification_aux :
    (∀ k : ℝ, (3/5 ≤ k ∧ k ≤ 8/5) ∨ k = 2 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ k : ℝ, 2 < k →
      ((1 / 4 : ℝ) : EReal) <
        RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))) := by
  refine ⟨?_, fun k hk => ExtThr.fails_gt_two k hk _ (fun _ _ => rfl)⟩
  rintro k (⟨k0, k1⟩ | hk)
  · rcases le_total k 1 with h | h
    · exact RegGen_antiextremized_pool.{u} k k0 h
    · exact RegGen_extremized_pool.{u}.1 k h k1
  · rw [hk]
    simp_rw [Real.rpow_two]
    exact RegGen_extremized_pool_two.{u}

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ k : ℝ, (3/5 ≤ k ∧ k ≤ 8/5) ∨ k = 2 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ k : ℝ, 2 < k →
      ((1 / 4 : ℝ) : EReal) <
        RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))) :=
  RegGen_extremized_pool_classification_aux.{u}
