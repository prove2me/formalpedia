-- Prove2me | Definitions.hex_be.hex_f7.Def_MTightCornerProxySelect
-- name    : MTightCornerProxySelect
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:21:24.009482+00:00
-- url     : https://prove2.me/theorems/bef7c986-8f2a-5297-962c-6779f258fd7b
-- title:
--   Matroid prophet module Submission.TightCorner.ProxySelect
-- statement:
--   Module `Submission.TightCorner.ProxySelect` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ProxySelect.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_74.hex_33.Def_MTightCornerProxyStep
import Definitions.hex_21.hex_8c.Def_MOAIProbabilityMatroidProphetProductSplit
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TightCorner.Proxy
open OAI.MatroidProphet Finset
variable {α : Type*} [DecidableEq α]

private theorem fall (x : ℝ) (_hx : 0 ≤ x) (hx' : x ≤ 1) (m : ℕ) (hm : 3 ≤ m*x) :
    (1-x)^m ≤ 1/20 := by
  have h := pow_le_pow_left₀ (sub_nonneg.mpr hx') (show 1-x ≤ Real.exp (-x) by linarith [Real.add_one_le_exp (-x)]) m
  rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg] at h
  have he : 20 ≤ Real.exp 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 3
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  exact h.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (he.trans (Real.exp_le_exp.mpr hm)))

private theorem descent (k : ℕ) (hk : 0 < k) (I W : Finset α) (F : Finset α → ℝ)
    (hn : ∀ V, 0 ≤ F V) (hc : ∀ V, k * F V ≤ I.card)
    (hd : ∀ V, k * F V + ∑ e ∈ I, F (insert e V) ≤ I.card * F V) :
    ∃ V : Finset α, (V.card : ℝ) ≤ W.card + 4 * (I.card : ℝ) / k ∧ W ⊆ V ∧ F V ≤ (I.card : ℝ) / k / 20 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  by_cases hI : I.card < k
  · have hh := hd W
    have hs := sum_nonneg (s := I) (fun e _ => hn (insert e W))
    have he : (I.card : ℝ) < k := by exact_mod_cast hI
    refine ⟨W,le_add_of_nonneg_right (by positivity),Subset.refl _,?_⟩
    have ht : F W ≤ 0 := by nlinarith [hn W]
    exact ht.trans (by positivity)
  have hi : k ≤ I.card := by omega
  have hi' : (k : ℝ) ≤ I.card := by exact_mod_cast hi
  have hnI := hk0.trans_le hi'
  let x : ℝ := k / (I.card : ℝ)
  have hx : 0 ≤ x := div_nonneg hk0.le hnI.le
  have h1 : x ≤ 1 := (div_le_one hnI).mpr hi'
  let m := 4 * I.card / k
  have aux (n : ℕ) : ∃ V : Finset α, V.card ≤ W.card + n ∧ W ⊆ V ∧ F V ≤ (1-x)^n * F W := by
    induction n with
    | zero => exact ⟨W,by simp,Subset.refl _,by simp⟩
    | succ n ih =>
      obtain ⟨V,hv,hw,hf⟩ := ih
      have hex : ∃ e ∈ I, F (insert e V) ≤ (1-x) * F V := by
        by_contra! hbad
        have hs := sum_lt_sum_of_nonempty (card_pos.mp (hk.trans_le hi)) hbad
        rw [sum_const,nsmul_eq_mul,← mul_assoc, mul_sub, mul_one, show (I.card : ℝ)*x = k by
          unfold x; rw [mul_div_cancel₀ _ hnI.ne']] at hs
        linarith [hd V]
      obtain ⟨e,_,he⟩ := hex
      refine ⟨insert e V,by have := card_insert_le e V; omega,hw.trans (subset_insert _ _),he.trans ?_⟩
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h1)
  obtain ⟨V,hv,hw,hf⟩ := aux m
  have hm : (m : ℝ) * k ≤ 4 * (I.card : ℝ) := by exact_mod_cast Nat.div_mul_le_self (4*I.card) k
  have hm' : 3 ≤ m*x := by
    unfold x
    rw [← mul_div_assoc,le_div_iff₀ hnI]
    have h : 4 * (I.card : ℝ) < (m+1 : ℝ)*k := by rw [mul_comm (m+1 : ℝ)]; exact_mod_cast Nat.lt_mul_div_succ (4*I.card) hk
    linarith
  refine ⟨V,?_,hw,hf.trans ?_⟩
  · exact (show (V.card : ℝ) ≤ W.card + (m : ℝ) by exact_mod_cast hv).trans (add_le_add le_rfl ((le_div_iff₀ hk0).mpr hm))
  · have h := mul_le_mul_of_nonneg_right (fall x hx h1 m hm') (hn W)
    have hc' := (le_div_iff₀ hk0).mpr (show F W * k ≤ (I.card : ℝ) from by rw [mul_comm]; exact hc W)
    linarith

/-- Selection happens *after averaging*: V does not depend on the sampled prefix. -/
theorem select [Fintype α] (k : ℕ) (hk : 0 < k) (I W : Finset α) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1) (f : Finset α → Finset α → ℕ)
    (hf : ∀ C, Price k I I.card (f C)) :
    ∃ V : Finset α, (V.card : ℝ) ≤ W.card + 4 * (I.card : ℝ) / k ∧ W ⊆ V ∧
      bitsExpectation q univ (fun C => (f C V : ℝ)) ≤ (I.card : ℝ) / k / 20 := by
  apply descent k hk I W (fun V => bitsExpectation q univ (fun C => (f C V : ℝ)))
  · intro V; exact bitsExpectation_nonneg q hq0 hq1 univ (fun _ _ => Nat.cast_nonneg _)
  · intro V
    rw [← bitsExpectation_mul_left,← bitsExpectation_const q univ (I.card : ℝ)]
    apply bitsExpectation_mono q hq0 hq1
    intro C _; exact_mod_cast (hf C).size V
  · intro V
    rw [← bitsExpectation_sum,← bitsExpectation_mul_left,← bitsExpectation_add,← bitsExpectation_mul_left]
    apply bitsExpectation_mono q hq0 hq1
    intro C _; exact_mod_cast (hf C).drop V

end TightCorner.Proxy


