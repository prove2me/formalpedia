-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_extremized_pool_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:17:36.751642+00:00
-- url     : https://prove2.me/submissions/e032bbaf-86bc-4177-84cd-95ea0aa75c1c

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_02.hex_60.Thm_PriorAgnosticAgg_RegGen_extremized_pool_iff

universe u

namespace PriorAgnosticAgg

namespace R01Ext

lemma reg01_le_gen (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

lemma reg01_ge (f : ℝ → ℝ → ℝ) :
    ((1 / 4 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_trans ?_ (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).1
  rw [EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg (f (1 / 2) (1 / 2) - 1 / 2)]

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

lemma fails01 (k : ℝ) (hk : 2 < k) (f : ℝ → ℝ → ℝ) (hf : ∀ a b, f a b = T k ((a + b) / 2)) :
    ((1 / 4 : ℝ) : EReal) < Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  set ε := (k - 2) / (8 * (k + 1)) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hε1 : ε < 1 / 8 := by rw [hε, div_lt_iff₀ (by linarith)]; linarith
  have hT := T_big k hk
  rw [← hε] at hT
  have e : f (1 / 2 + ε) (1 / 2 + ε) = T k (1 / 2 + ε) := by
    rw [hf, show (1 / 2 + ε + (1 / 2 + ε)) / 2 = 1 / 2 + ε by ring]
  have h := (RegGen_ge_diag.{u} f (1 / 2 + ε) ⟨by linarith, by linarith⟩).1
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) h
  rw [e]
  have hd : ε < T k (1 / 2 + ε) - (1 / 2 + ε) := by linarith
  nlinarith

end R01Ext

/-- **Known states `{0,1}`: exact threshold for extremizing the average.** For every `k ≥ 1/5`,
the pool `A^k / (A^k + (1-A)^k)`, `A = (x₁+x₂)/2`, has worst-case regret `1/4` over the
information structures with known states `{0,1}` if and only if `k ≤ 2`. -/
theorem Reg01_extremized_pool_iff_aux :
    ∀ k : ℝ, 1/5 ≤ k →
      (Reg.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by
  intro k hk
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h2 := R01Ext.fails01.{u} k hc _ (fun _ _ => rfl)
    exact lt_irrefl _ (lt_of_lt_of_eq h2 h)
  · intro hk2
    have hg := (RegGen_extremized_pool_iff.{u} k hk).2 hk2
    exact le_antisymm ((R01Ext.reg01_le_gen.{u} _).trans hg.le) (R01Ext.reg01_ge.{u} _)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ∀ k : ℝ, 1/5 ≤ k →
      (Reg.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) :=
  Reg01_extremized_pool_iff_aux.{u}
