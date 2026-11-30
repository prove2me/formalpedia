-- Prove2me | solution 1 for MildHamilton.Main.hypergeom_tails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:22:58.13458+00:00
-- url     : https://prove2.me/submissions/99d6e813-d20f-4138-9f3b-69c41d365428

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral

open Finset

namespace MHx_HG

open Classical

/-- ratio of binomials -/
lemma choose_ratio (n s : ℕ) (hs : s ≤ n) : ∀ j, j ≤ s →
    ((n - j).choose (s - j) : ℝ) * (n : ℝ) ^ j ≤ (s : ℝ) ^ j * (n.choose s : ℝ) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : j ≤ s := by omega
    have h1 := ih hj'
    -- (n-j) * choose (n-j-1) (s-j-1) = choose (n-j) (s-j) * (s-j)
    have key : ((n - j : ℕ) : ℝ) * ((n - (j + 1)).choose (s - (j + 1)) : ℝ) =
        ((n - j).choose (s - j) : ℝ) * ((s - j : ℕ) : ℝ) := by
      have := Nat.add_one_mul_choose_eq (n - (j + 1)) (s - (j + 1))
      have e1 : n - (j + 1) + 1 = n - j := by omega
      have e2 : s - (j + 1) + 1 = s - j := by omega
      rw [e1, e2] at this
      exact_mod_cast this
    have hnj : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by
      have : 0 < n - j := by omega
      exact_mod_cast this
    have hcast1 : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by
      rw [Nat.cast_sub (by omega)]
    have hcast2 : ((s - j : ℕ) : ℝ) = (s : ℝ) - j := by
      rw [Nat.cast_sub (by omega)]
    have hsn : (s : ℝ) ≤ n := by exact_mod_cast hs
    have hjs : (j : ℝ) < s := by exact_mod_cast (show j < s by omega)
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hc0 : (0 : ℝ) ≤ ((n - j).choose (s - j) : ℝ) := by positivity
    -- multiply target by (n-j) > 0
    rw [← mul_le_mul_iff_of_pos_left hnj]
    calc ((n - j : ℕ) : ℝ) * (((n - (j + 1)).choose (s - (j + 1)) : ℝ) * (n : ℝ) ^ (j + 1))
        = ((n - j).choose (s - j) : ℝ) * ((s : ℝ) - j) * (n : ℝ) ^ (j + 1) := by
          rw [← mul_assoc, key, hcast2]
      _ = (((n - j).choose (s - j) : ℝ) * (n : ℝ) ^ j) * (((s : ℝ) - j) * n) := by ring
      _ ≤ ((s : ℝ) ^ j * (n.choose s : ℝ)) * (((s : ℝ) - j) * n) := by
          apply mul_le_mul_of_nonneg_right h1
          have : (0:ℝ) ≤ (s : ℝ) - j := by linarith
          positivity
      _ ≤ ((s : ℝ) ^ j * (n.choose s : ℝ)) * (s * ((n : ℝ) - j)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hj0 : (0:ℝ) ≤ j := by positivity
          nlinarith
      _ = ((n - j : ℕ) : ℝ) * ((s : ℝ) ^ (j + 1) * (n.choose s : ℝ)) := by
          rw [hcast1]; ring

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma superset_count_le (S : Finset α) (s : ℕ) (hs : s ≤ Fintype.card α) :
    (((powersetCard s (univ : Finset α)).filter (fun U => S ⊆ U)).card : ℝ) ≤
      ((s : ℝ) / Fintype.card α) ^ S.card * ((Fintype.card α).choose s : ℝ) := by
  set n := Fintype.card α
  by_cases hSs : S.card ≤ s
  · have heq : (powersetCard s (univ : Finset α)).filter (fun U => S ⊆ U) =
        (powersetCard (s - S.card) (univ \ S)).image (fun T => T ∪ S) := by
      ext U
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
      constructor
      · rintro ⟨hU, hSU⟩
        refine ⟨U \ S, ⟨?_, ?_⟩, ?_⟩
        · exact sdiff_subset_sdiff (subset_univ _) le_rfl
        · rw [card_sdiff_of_subset hSU, hU]
        · exact sdiff_union_of_subset hSU
      · rintro ⟨T, ⟨hT, hTc⟩, rfl⟩
        refine ⟨?_, subset_union_right⟩
        have hd : Disjoint T S := by
          rw [disjoint_left]; intro x hx hxS
          have := hT hx; simp at this; exact this hxS
        rw [card_union_of_disjoint hd, hTc]; omega
    rw [heq, card_image_of_injOn]
    · rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]
      have h := choose_ratio n s hs S.card hSs
      rcases Nat.eq_zero_or_pos S.card with hz | hz
      · rw [hz]; simp; exact le_rfl
      have hn : 0 < n := by omega
      have hnr : (0:ℝ) < (n:ℝ) ^ S.card := by positivity
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hnr]
      exact h
    · intro T1 hT1 T2 hT2 h12
      simp only [Finset.mem_coe, mem_powersetCard] at hT1 hT2
      have d1 : Disjoint T1 S := by
        rw [disjoint_left]; intro x hx hxS; have := hT1.1 hx; simp at this; exact this hxS
      have d2 : Disjoint T2 S := by
        rw [disjoint_left]; intro x hx hxS; have := hT2.1 hx; simp at this; exact this hxS
      simp only at h12
      rw [← union_sdiff_cancel_right d1, ← union_sdiff_cancel_right d2, h12]
  · have : (powersetCard s (univ : Finset α)).filter (fun U => S ⊆ U) = ∅ := by
      ext U
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, notMem_empty, iff_false,
        not_and]
      intro hU hSU
      have := card_le_card hSU
      omega
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- moment generating bound -/
lemma mgf_bound (N : Finset α) (s : ℕ) (hs : s ≤ Fintype.card α) (f g : ℝ) (hf : 0 ≤ f)
    (hg : 0 ≤ g) :
    ∑ U ∈ powersetCard s (univ : Finset α), ∏ u ∈ N, ((if u ∈ U then f else 0) + g) ≤
      (g + f * ((s : ℝ) / Fintype.card α)) ^ N.card * ((Fintype.card α).choose s : ℝ) := by
  set p : ℝ := (s : ℝ) / Fintype.card α
  have hp : 0 ≤ p := by positivity
  calc ∑ U ∈ powersetCard s (univ : Finset α), ∏ u ∈ N, ((if u ∈ U then f else 0) + g)
      = ∑ U ∈ powersetCard s (univ : Finset α), ∑ t ∈ N.powerset,
          (if t ⊆ U then f ^ t.card else 0) * g ^ (N \ t).card := by
        refine sum_congr rfl (fun U _ => ?_)
        rw [prod_add]
        refine sum_congr rfl (fun t _ => ?_)
        rw [prod_ite_zero, prod_const, prod_const]
        congr 1
    _ = ∑ t ∈ N.powerset, (f ^ t.card * g ^ (N \ t).card) *
          (((powersetCard s (univ : Finset α)).filter (fun U => t ⊆ U)).card : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl (fun t _ => ?_)
        rw [← sum_boole, mul_sum]
        refine sum_congr rfl (fun U _ => ?_)
        split_ifs <;> simp
    _ ≤ ∑ t ∈ N.powerset, (f ^ t.card * g ^ (N \ t).card) *
          (p ^ t.card * ((Fintype.card α).choose s : ℝ)) := by
        refine sum_le_sum (fun t _ => ?_)
        exact mul_le_mul_of_nonneg_left (superset_count_le t s hs) (by positivity)
    _ = (∑ t ∈ N.powerset, (∏ i ∈ t, f * p) * ∏ i ∈ N \ t, g) *
          ((Fintype.card α).choose s : ℝ) := by
        rw [sum_mul]
        refine sum_congr rfl (fun t _ => ?_)
        rw [prod_const, prod_const, mul_pow]; ring
    _ = (g + f * p) ^ N.card * ((Fintype.card α).choose s : ℝ) := by
        rw [← prod_add (fun _ => f * p) (fun _ => g) N, prod_const]
        congr 1; ring

lemma count_mul_le_sum {β : Type*} (samp : Finset β) (E : β → Prop) (w : β → ℝ)
    (hw : ∀ b ∈ samp, 0 ≤ w b) (c : ℝ) (hc : ∀ b ∈ samp, E b → c ≤ w b) :
    ((samp.filter E).card : ℝ) * c ≤ ∑ b ∈ samp, w b := by
  calc ((samp.filter E).card : ℝ) * c = ∑ b ∈ samp.filter E, c := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ samp.filter E, w b := sum_le_sum (fun b hb => by
        rw [mem_filter] at hb; exact hc b hb.1 hb.2)
    _ ≤ ∑ b ∈ samp, w b := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun b hb _ => hw b hb)

lemma exp_card_eq (N U : Finset α) (θ : ℝ) :
    Real.exp (θ * ((U ∩ N).card : ℝ)) = ∏ u ∈ N, ((if u ∈ U then Real.exp θ - 1 else 0) + 1) := by
  have : ∀ u ∈ N, ((if u ∈ U then Real.exp θ - 1 else 0) + 1) =
      Real.exp (θ * (if u ∈ U then (1:ℝ) else 0)) := by
    intro u _; split_ifs <;> simp
  rw [prod_congr rfl this, ← Real.exp_sum, ← mul_sum, sum_boole]
  congr 4
  ext x; simp [and_comm]

/-- upper Chernoff, generic θ -/
lemma upper_gen (N : Finset α) (s : ℕ) (hs : s ≤ Fintype.card α) (θ x : ℝ) (hθ : 0 ≤ θ) :
    (((powersetCard s (univ : Finset α)).filter (fun U => x ≤ ((U ∩ N).card : ℝ))).card : ℝ) ≤
      Real.exp (((N.card : ℝ) * s / Fintype.card α) * (Real.exp θ - 1) - θ * x) *
        ((powersetCard s (univ : Finset α)).card : ℝ) := by
  set μ := (N.card : ℝ) * s / Fintype.card α
  have hsum := mgf_bound N s hs (Real.exp θ - 1) 1 (by linarith [Real.add_one_le_exp θ]) zero_le_one
  have hcnt := count_mul_le_sum (powersetCard s (univ : Finset α)) (fun U => x ≤ ((U ∩ N).card : ℝ))
    (fun U => Real.exp (θ * ((U ∩ N).card : ℝ))) (fun _ _ => (Real.exp_pos _).le)
    (Real.exp (θ * x)) (fun U _ hU => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hU hθ))
  simp_rw [exp_card_eq N _ θ] at hcnt
  have hbase : (1 + (Real.exp θ - 1) * ((s : ℝ) / Fintype.card α)) ^ N.card ≤ Real.exp (μ * (Real.exp θ - 1)) := by
    have h0 : 0 ≤ 1 + (Real.exp θ - 1) * ((s : ℝ) / Fintype.card α) := by
      have : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
      positivity
    calc (1 + (Real.exp θ - 1) * ((s : ℝ) / Fintype.card α)) ^ N.card
        ≤ (Real.exp ((Real.exp θ - 1) * ((s : ℝ) / Fintype.card α))) ^ N.card := by
          apply pow_le_pow_left₀ h0
          linarith [Real.add_one_le_exp ((Real.exp θ - 1) * ((s : ℝ) / Fintype.card α))]
      _ = Real.exp (μ * (Real.exp θ - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; simp only [μ]; ring
  rw [card_powersetCard, card_univ]
  have hepos := Real.exp_pos (θ * x)
  have key : (((powersetCard s (univ : Finset α)).filter (fun U => x ≤ ((U ∩ N).card : ℝ))).card : ℝ) *
      Real.exp (θ * x) ≤ Real.exp (μ * (Real.exp θ - 1)) * ((Fintype.card α).choose s : ℝ) := by
    refine hcnt.trans (hsum.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [add_comm] using hbase
  rw [show μ * (Real.exp θ - 1) - θ * x = μ * (Real.exp θ - 1) + (-(θ * x)) by ring, Real.exp_add,
    mul_comm (Real.exp (μ * (Real.exp θ - 1))), mul_assoc, Real.exp_neg]
  rw [le_inv_mul_iff₀ hepos]
  linarith [key]

lemma compl_sum (s : ℕ) (hs : s ≤ Fintype.card α) (F : Finset α → ℝ) :
    ∑ U ∈ powersetCard s (univ : Finset α), F Uᶜ =
      ∑ U ∈ powersetCard (Fintype.card α - s) (univ : Finset α), F U := by
  apply sum_nbij' (fun U => Uᶜ) (fun U => Uᶜ)
  · intro U hU; simp only [mem_powersetCard, subset_univ, true_and] at hU ⊢
    rw [card_compl, hU]
  · intro U hU; simp only [mem_powersetCard, subset_univ, true_and] at hU ⊢
    rw [card_compl, hU]; omega
  · intro U _; simp
  · intro U _; simp
  · intro U _; simp

/-- lower Chernoff, generic θ -/
lemma lower_gen (N : Finset α) (s : ℕ) (hs : s ≤ Fintype.card α) (θ y : ℝ) (hθ : 0 ≤ θ) :
    (((powersetCard s (univ : Finset α)).filter (fun U => ((U ∩ N).card : ℝ) ≤ y)).card : ℝ) ≤
      Real.exp (-(((N.card : ℝ) * s / Fintype.card α) * (1 - Real.exp (-θ))) + θ * y) *
        ((powersetCard s (univ : Finset α)).card : ℝ) := by
  set μ := (N.card : ℝ) * s / Fintype.card α
  set n := Fintype.card α
  have hq : Real.exp (-θ) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hq0 := Real.exp_pos (-θ)
  have hsum := mgf_bound N (n - s) (Nat.sub_le _ _) (1 - Real.exp (-θ)) (Real.exp (-θ))
    (by linarith) hq0.le
  have hrw : ∀ U : Finset α, Real.exp (-θ * ((U ∩ N).card : ℝ)) =
      ∏ u ∈ N, ((if u ∈ Uᶜ then 1 - Real.exp (-θ) else 0) + Real.exp (-θ)) := by
    intro U
    have : ∀ u ∈ N, ((if u ∈ Uᶜ then 1 - Real.exp (-θ) else 0) + Real.exp (-θ)) =
        Real.exp (-θ * (if u ∈ U then (1:ℝ) else 0)) := by
      intro u _; by_cases h : u ∈ U <;> simp [h]
    rw [prod_congr rfl this, ← Real.exp_sum, ← mul_sum, sum_boole]
    congr 4
    ext x; simp [and_comm]
  have hcnt := count_mul_le_sum (powersetCard s (univ : Finset α)) (fun U => ((U ∩ N).card : ℝ) ≤ y)
    (fun U => Real.exp (-θ * ((U ∩ N).card : ℝ))) (fun _ _ => (Real.exp_pos _).le)
    (Real.exp (-θ * y)) (fun U _ hU => Real.exp_le_exp.mpr (by nlinarith))
  simp_rw [hrw] at hcnt
  rw [compl_sum s hs (fun U => ∏ u ∈ N, ((if u ∈ U then 1 - Real.exp (-θ) else 0) + Real.exp (-θ)))]
    at hcnt
  have hNn : N.card ≤ n := card_le_univ N
  have hbase : (Real.exp (-θ) + (1 - Real.exp (-θ)) * (((n - s : ℕ) : ℝ) / n)) ^ N.card ≤
      Real.exp (-(μ * (1 - Real.exp (-θ)))) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have : N.card = 0 := by omega
      simp [this, μ, hn]
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hb : Real.exp (-θ) + (1 - Real.exp (-θ)) * (((n - s : ℕ) : ℝ) / n) =
        1 + (-((1 - Real.exp (-θ)) * ((s : ℝ) / n))) := by
      rw [Nat.cast_sub hs]; field_simp; ring
    rw [hb]
    have h0 : 0 ≤ 1 + (-((1 - Real.exp (-θ)) * ((s : ℝ) / n))) := by
      have : (s:ℝ) / n ≤ 1 := by rw [div_le_one hnr]; exact_mod_cast hs
      have : 0 ≤ (s:ℝ) / n := by positivity
      nlinarith
    calc (1 + (-((1 - Real.exp (-θ)) * ((s : ℝ) / n)))) ^ N.card
        ≤ (Real.exp (-((1 - Real.exp (-θ)) * ((s : ℝ) / n)))) ^ N.card := by
          apply pow_le_pow_left₀ h0
          linarith [Real.add_one_le_exp (-((1 - Real.exp (-θ)) * ((s : ℝ) / n)))]
      _ = Real.exp (-(μ * (1 - Real.exp (-θ)))) := by
          rw [← Real.exp_nat_mul]; congr 1; simp only [μ]; ring
  have hch : (n.choose (n - s) : ℝ) = n.choose s := by rw [Nat.choose_symm hs]
  rw [card_powersetCard, card_univ]
  have hepos := Real.exp_pos (-θ * y)
  have key : (((powersetCard s (univ : Finset α)).filter (fun U => ((U ∩ N).card : ℝ) ≤ y)).card : ℝ) *
      Real.exp (-θ * y) ≤ Real.exp (-(μ * (1 - Real.exp (-θ)))) * (n.choose s : ℝ) := by
    refine hcnt.trans (hsum.trans ?_)
    rw [hch]
    exact mul_le_mul_of_nonneg_right hbase (by positivity)
  rw [show -(μ * (1 - Real.exp (-θ))) + θ * y = -(μ * (1 - Real.exp (-θ))) + (-(-θ * y)) by ring,
    Real.exp_add, mul_comm (Real.exp (-(μ * (1 - Real.exp (-θ))))), mul_assoc, Real.exp_neg]
  rw [le_inv_mul_iff₀ hepos]
  linarith [key]

lemma log_one_add_ge (ε : ℝ) (hε : 0 ≤ ε) : 2 * ε / (2 + ε) ≤ Real.log (1 + ε) := by
  set y := ε / (2 + ε) with hydef
  have h2 : (0:ℝ) < 2 + ε := by linarith
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hydef, div_lt_one h2]; linarith
  have habs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have h0 := le_hasSum hs 0 (fun j _ => by positivity)
  have hlog : Real.log (1 + y) - Real.log (1 - y) = Real.log (1 + ε) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    rw [hydef]; field_simp; ring
  rw [hlog] at h0
  have : 2 * ε / (2 + ε) = 2 * y := by rw [hydef]; ring
  rw [this]
  simpa using h0

lemma neg_log_one_sub_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1 - x) ≤ x + x ^ 2 / (2 * (1 - x)) := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hg1 : HasSum (fun n : ℕ => x ^ (n + 1) / 2) (x / (1 - x) / 2) := by
    have := (hasSum_geometric_of_lt_one hx0 hx1).mul_left x
    have := this.div_const 2
    have e1 : (fun n : ℕ => x ^ (n + 1) / 2) = fun i => x * x ^ i / 2 := by funext n; ring
    rw [e1, show x / (1 - x) / 2 = x * (1 - x)⁻¹ / 2 by ring]
    exact this
  have hg2 : HasSum (fun n : ℕ => if n = 0 then x / 2 else 0) (x / 2) := by
    convert hasSum_ite_eq 0 (x / 2) using 1
  have hg := hg1.add hg2
  have hle := hasSum_le (fun n => ?_) hs hg
  · have hx1' : (0:ℝ) < 1 - x := by linarith
    have : x / (1 - x) / 2 + x / 2 = x + x ^ 2 / (2 * (1 - x)) := by
      field_simp; ring
    linarith
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have hn : (2:ℝ) ≤ (n:ℝ) + 1 := by
        have : (1:ℝ) ≤ n := by exact_mod_cast h
        linarith
      have hp : 0 ≤ x ^ (n + 1) := by positivity
      rw [if_neg (by omega), add_zero, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith

end MHx_HG

open MHx_HG in
open Classical in
theorem solution {α : Type*} [Fintype α] [DecidableEq α] (N : Finset α) (s : ℕ)
    (hs : s ≤ Fintype.card α) :
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      MildHamilton.Main.UniformProbLE (Finset.powersetCard s (Finset.univ : Finset α))
        (fun U => (1 + ε) * ((N.card : ℝ) * s / Fintype.card α) ≤ ((U ∩ N).card : ℝ))
        (Real.exp (-(ε ^ 2 * ((N.card : ℝ) * s / Fintype.card α) / 3)))) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      MildHamilton.Main.UniformProbLE (Finset.powersetCard s (Finset.univ : Finset α))
        (fun U => ((U ∩ N).card : ℝ) ≤ (1 - ε) * ((N.card : ℝ) * s / Fintype.card α))
        (Real.exp (-(ε ^ 2 * ((N.card : ℝ) * s / Fintype.card α) / 2)))) ∧
    (∀ x : ℝ, 7 * ((N.card : ℝ) * s / Fintype.card α) ≤ x →
      MildHamilton.Main.UniformProbLE (Finset.powersetCard s (Finset.univ : Finset α))
        (fun U => x ≤ ((U ∩ N).card : ℝ)) (Real.exp (-x))) := by
  have hμ : 0 ≤ (N.card : ℝ) * s / Fintype.card α := by positivity
  set μ := (N.card : ℝ) * s / Fintype.card α with hμdef
  have hcard0 : (0:ℝ) ≤ ((powersetCard s (univ : Finset α)).card : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε0 hε1
    unfold MildHamilton.Main.UniformProbLE
    have h := upper_gen N s hs (Real.log (1 + ε)) ((1 + ε) * μ) (Real.log_nonneg (by linarith))
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right ?_ hcard0))
    · congr 2
    · apply Real.exp_le_exp.mpr
      rw [Real.exp_log (by linarith)]
      have hl := log_one_add_ge ε hε0
      have h2 : (0:ℝ) < 2 + ε := by linarith
      have hl' : 2 * ε ≤ Real.log (1 + ε) * (2 + ε) := by
        rw [div_le_iff₀ h2] at hl; exact hl
      -- μ ε - log(1+ε)(1+ε)μ ≤ -ε²μ/3
      have : ε ^ 2 / 3 ≤ (1 + ε) * Real.log (1 + ε) - ε := by
        have hlog0 : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
        -- (1+ε) log ≥ (1+ε) 2ε/(2+ε); so (1+ε)log - ε ≥ ε²/(2+ε) ≥ ε²/3
        have hA : (1 + ε) * (2 * ε) ≤ (1 + ε) * (Real.log (1 + ε) * (2 + ε)) :=
          mul_le_mul_of_nonneg_left hl' (by linarith)
        nlinarith [sq_nonneg ε]
      nlinarith
  · intro ε hε0 hε1
    unfold MildHamilton.Main.UniformProbLE
    have hθ : 0 ≤ -Real.log (1 - ε) := by
      rw [neg_nonneg]; exact Real.log_nonpos (by linarith) (by linarith)
    have h := lower_gen N s hs (-Real.log (1 - ε)) ((1 - ε) * μ) hθ
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right ?_ hcard0))
    · congr 2
    · apply Real.exp_le_exp.mpr
      rw [neg_neg, Real.exp_log (by linarith)]
      have hb := neg_log_one_sub_le ε hε0 hε1
      have h1 : (0:ℝ) < 1 - ε := by linarith
      have hb' : (1 - ε) * (-Real.log (1 - ε)) ≤ ε - ε ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_left hb h1.le
        have e : (1 - ε) * (ε + ε ^ 2 / (2 * (1 - ε))) = ε - ε ^ 2 / 2 := by
          field_simp; ring
        linarith
      nlinarith
  · intro x hx
    unfold MildHamilton.Main.UniformProbLE
    have h := upper_gen N s hs 2 x (by norm_num)
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right ?_ hcard0))
    · congr 2
    · apply Real.exp_le_exp.mpr
      have he : Real.exp 2 ≤ 8 := by
        have h1 := Real.exp_one_lt_d9
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [this]; nlinarith [Real.exp_pos 1]
      nlinarith
