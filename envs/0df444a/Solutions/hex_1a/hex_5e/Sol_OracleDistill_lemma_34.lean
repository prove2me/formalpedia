-- Prove2me | solution 1 for OracleDistill.lemma_34
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:33:22.574372+00:00
-- url     : https://prove2.me/submissions/c9907994-15da-4f18-bed8-f8321da8897a

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Theorems.hex_f0.hex_67.Thm_OracleDistill_lemma_29
import Theorems.hex_e3.hex_0c.Thm_OracleDistill_lemma_30
import Theorems.hex_2c.hex_12.Thm_OracleDistill_lemma_31
import Theorems.hex_fe.hex_47.Thm_OracleDistill_lemma_32
import Theorems.hex_7e.hex_0d.Thm_OracleDistill_lemma_4
import Theorems.hex_a9.hex_53.Thm_OracleDistill_lemma_33
import Theorems.hex_f1.hex_80.Thm_OracleDistill_lemma_5

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L30

def supp {n : ℕ} (c : Bits n) : Finset (Fin n) := Finset.univ.filter fun i => c i = true

lemma weight_eq {n : ℕ} (c : Bits n) : weight c = (supp c).card := rfl

lemma dotB_eq {n : ℕ} (a z : Bits n) : dotB a z = (supp a ∩ supp z).card := by
  unfold dotB supp
  congr 1
  ext i
  simp

lemma supp_bij {n : ℕ} (k : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), f (supp c) =
      ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f T := by
  apply Finset.sum_nbij' (fun c => supp c) (fun T i => decide (i ∈ T))
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [Finset.mem_powersetCard, ← weight_eq, hc]
  · intro T hT
    have hT' := Finset.mem_powersetCard.mp hT
    have hf : supp (fun i => decide (i ∈ T)) = T := by ext i; simp [supp]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [weight_eq, hf]; exact hT'.2
  · intro c _; funext i; simp [supp]
  · intro T _; ext i; simp [supp]
  · intro c _; rfl

lemma count_inter {n : ℕ} (S : Finset (Fin n)) (k j : ℕ) (hj : j ≤ k) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
      fun T => (T ∩ S).card = j).card = S.card.choose j * (n - S.card).choose (k - j) := by
  have hSc : (Sᶜ).card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← hSc, ← Finset.card_powersetCard j S, ← Finset.card_powersetCard (k - j) Sᶜ,
    ← Finset.card_product]
  symm
  apply Finset.card_nbij' (fun AB => AB.1 ∪ AB.2) (fun T => (T ∩ S, T \ S))
  · intro AB hAB
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := hAB
    have hdisj : Disjoint AB.1 AB.2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := hB1 hx2
      rw [Finset.mem_compl] at this
      exact this (hA1 hx1)
    have hBS : AB.2 ∩ S = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hx hxS; have := hB1 hx; rw [Finset.mem_compl] at this; exact this hxS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hA2, hB2]; omega
    · rw [Finset.union_inter_distrib_right, hBS, Finset.union_empty,
        Finset.inter_eq_left.mpr hA1, hA2]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨-, hTk⟩, hTj⟩ := hT
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hTj⟩, ⟨?_, ?_⟩⟩
    · intro x hx; rw [Finset.mem_sdiff] at hx; exact Finset.mem_compl.mpr hx.2
    · have := Finset.card_sdiff_add_card_inter T S
      omega
  · intro AB hAB
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hA1, -⟩, ⟨hB1, -⟩⟩ := hAB
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact hx
        · have := hB1 hx; rw [Finset.mem_compl] at this; exact absurd hxS this
      · intro hx; exact ⟨Or.inl hx, hA1 hx⟩
    · simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact absurd (hA1 hx) hxS
        · exact hx
      · intro hx
        have := hB1 hx; rw [Finset.mem_compl] at this
        exact ⟨Or.inr hx, this⟩
  · intro T _
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

lemma kraw_eq {n : ℕ} (k : ℕ) (z : Bits n) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), (-1 : ℝ) ^ dotB c z =
      kraw n k (weight z) := by
  simp_rw [dotB_eq]
  rw [supp_bij k (fun T => (-1 : ℝ) ^ (T ∩ supp z).card)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => (T ∩ supp z).card) (t := Finset.range (k + 1))]
  · unfold kraw
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by simp at hj; omega
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, nsmul_eq_mul, count_inter (supp z) k j hjk, ← weight_eq]
    push_cast
    ring
  · intro T hT
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := T) (s₂ := supp z))
    rw [(Finset.mem_powersetCard.mp hT).2] at this
    simp only [Finset.mem_range]; omega

lemma chi_prod {n : ℕ} (a z : Bits n) :
    (-1 : ℝ) ^ dotB a z = ∏ i, (if (a i && z i) = true then (-1 : ℝ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma chi_xor {n : ℕ} (a b z : Bits n) :
    (-1 : ℝ) ^ dotB a z * (-1 : ℝ) ^ dotB b z = (-1 : ℝ) ^ dotB (xorB a b) z := by
  rw [chi_prod, chi_prod, chi_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases z i <;> simp

lemma xor_self_eq {n : ℕ} (a b : Bits n) : xorB a b = (fun _ => false) ↔ a = b := by
  constructor
  · intro h; funext i; have := congrFun h i; unfold xorB at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h; subst h; funext i; unfold xorB; simp

lemma weight_zero_iff {n : ℕ} (c : Bits n) : weight c = 0 ↔ c = fun _ => false := by
  unfold weight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; have := h (Finset.mem_univ i); simpa using this
  · intro h i _; rw [h]; simp

lemma weight_le {n : ℕ} (c : Bits n) : weight c ≤ n := by
  unfold weight
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => c i = true)
  rwa [Finset.card_univ, Fintype.card_fin] at this

lemma card_weight {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have := supp_bij (n := n) j (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this


lemma chi_sum {n : ℕ} (d : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB d z = if d = (fun _ => false) then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_prod]
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => if (d i && b) = true then (-1 : ℝ) else 1)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  have e : ∀ i, ∑ b ∈ (Finset.univ : Finset Bool), (if (d i && b) = true then (-1 : ℝ) else 1) =
      if d i = true then 0 else 2 := by
    intro i; cases d i <;> simp <;> norm_num
  simp_rw [e]
  split_ifs with hd
  · subst hd; simp
  · obtain ⟨i, hi⟩ : ∃ i, d i = true := by
      by_contra hc; push_neg at hc; apply hd; funext i; simpa using hc i
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

lemma sum_weight {n : ℕ} (f : ℕ → ℝ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * f w = ∑ z : Bits n, f (weight z) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun z : Bits n => weight z) (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le z)))]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), Finset.sum_const,
    nsmul_eq_mul, card_weight]

lemma kraw_sq_sum {n : ℕ} (k : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * kraw n k w ^ 2 = 2 ^ n * n.choose k := by
  rw [sum_weight (fun w => kraw n k w ^ 2)]
  simp_rw [← kraw_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k),
      ∑ c' ∈ (Finset.univ.filter fun c : Bits n => weight c = k), ∑ z : Bits n,
        (-1 : ℝ) ^ dotB c z * (-1 : ℝ) ^ dotB c' z = 2 ^ n := by
    intro c hc
    simp_rw [chi_xor, chi_sum, xor_self_eq]
    rw [Finset.sum_ite_eq]
    rw [if_pos hc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun c : Bits n => weight c = k)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, card_weight, nsmul_eq_mul]
  ring

lemma orth {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n k w ^ 2 = 1 := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have e : ∀ w, piBin n w * Rk n k w ^ 2 = ((n.choose w : ℝ) * kraw n k w ^ 2) / (2 ^ n * n.choose k) := by
    intro w
    unfold piBin Rk
    rw [div_pow, Real.sq_sqrt hc.le]
    field_simp
  simp_rw [e]
  rw [← Finset.sum_div, kraw_sq_sum, div_self (by positivity)]

lemma Rk_big {n : ℕ} (k w : ℕ) (hk : n < k) : Rk n k w = 0 := by
  unfold Rk
  rw [Nat.choose_eq_zero_of_lt hk]
  simp

lemma kraw_zero {n : ℕ} (k : ℕ) : kraw n k 0 = n.choose k := by
  unfold kraw
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]; simp
  · intro h; simp at h

lemma ZW_le {n : ℕ} (β : ℝ) : 0 ≤ ZW n β ∧ ZW n β ≤ 1 := by
  unfold ZW
  constructor
  · apply Finset.sum_nonneg; intro w _; split_ifs
    · unfold piBin; positivity
    · exact le_rfl
  · calc ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then piBin n w else 0)
        ≤ ∑ w ∈ Finset.range (n + 1), piBin n w := by
          apply Finset.sum_le_sum; intro w _; split_ifs
          · exact le_rfl
          · unfold piBin; positivity
      _ = 1 := by
          unfold piBin
          rw [← Finset.sum_div]
          have : (∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ)) = 2 ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [this, div_self (by positivity)]

/-- The binomial mass outside the window. -/
lemma tail_mass (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else piBin n w) ≤
      2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) := by
  set lam := 1 / 2 - β with hlam
  have hl0 : 0 < lam := by rw [hlam]; linarith
  have hl1 : lam ≤ 1 / 2 := by rw [hlam]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM := (lemma_4 n hn).2.1 lam hl0 hl1 (Nat.floor (lam * n)) (Nat.floor_le (by positivity))
  -- the lower tail
  have hlow : ∑ w ∈ Finset.range (n + 1), (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) ≤
      (Mr n (Nat.floor (lam * n)) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    unfold Mr; push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_range] at hw ⊢
      have := Nat.le_floor hw.2
      omega
    · intro w _ _; positivity
  have hup : ∑ w ∈ Finset.range (n + 1), (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0) =
      ∑ w ∈ Finset.range (n + 1), (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro w hw
    have hw' : w ≤ n := by simp at hw; omega
    have e1 : n + 1 - 1 - w = n - w := by omega
    rw [e1, Nat.choose_symm hw']
    have : ((n - w : ℕ) : ℝ) = (n : ℝ) - w := by push_cast [Nat.cast_sub hw']; ring
    rw [this]
    congr 1
    apply propext
    constructor <;> intro h <;> linarith
  have hsplit : ∀ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else (n.choose w : ℝ)) ≤
      (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) +
        (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0) := by
    intro w hw
    have hw' : w ≤ n := by simp at hw; omega
    have hc : (0 : ℝ) ≤ n.choose w := by positivity
    have hi1 : (0 : ℝ) ≤ (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) := by
      split_ifs <;> linarith
    have hi2 : (0 : ℝ) ≤ (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0) := by
      split_ifs <;> linarith
    by_cases hW : InWindow n β w
    · rw [if_pos hW]; linarith
    · rw [if_neg hW]
      have hor : (w : ℝ) ≤ lam * n ∨ (n : ℝ) - w ≤ lam * n := by
        unfold InWindow at hW
        push_neg at hW
        by_cases hw0 : 1 ≤ w
        · have := hW hw0 hw'
          rw [le_abs] at this
          rcases this with h | h
          · right; rw [hlam]; linarith
          · left; rw [hlam]; linarith
        · have : w = 0 := by omega
          subst this
          left; simp; positivity
      rcases hor with h | h
      · rw [if_pos h]; linarith
      · rw [if_pos h]; linarith
  have hsum : ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else (n.choose w : ℝ)) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) * H2 lam) := by
    calc _ ≤ ∑ w ∈ Finset.range (n + 1), ((if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) +
          (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0)) := Finset.sum_le_sum hsplit
      _ = 2 * ∑ w ∈ Finset.range (n + 1), (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, hup]; ring
      _ ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * H2 lam) := by linarith
  have e : ∀ w, (if InWindow n β w then 0 else piBin n w) =
      (if InWindow n β w then 0 else (n.choose w : ℝ)) / 2 ^ n := by
    intro w; unfold piBin; split_ifs <;> simp
  simp_rw [e]
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  have h2n : (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) * 2 ^ n = (2 : ℝ) ^ ((n : ℝ) * H2 lam) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    unfold Ibeta; rw [hlam]; ring
  nlinarith [h2n]

lemma sqrt_two_rpow (x : ℝ) : Real.sqrt ((2 : ℝ) ^ x) = (2 : ℝ) ^ (x / 2) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← Real.rpow_add (by norm_num)]
  ring_nf

end L30

namespace W42K

open L30

lemma kraw_mul_sum {n : ℕ} (i j : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * (kraw n i w * kraw n j w) =
      if i = j then (2 : ℝ) ^ n * n.choose i else 0 := by
  rw [sum_weight (fun w => kraw n i w * kraw n j w)]
  simp_rw [← kraw_eq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun c : Bits n => weight c = j)]
  have e : ∀ c c' : Bits n, ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * (-1 : ℝ) ^ dotB c' z =
      if c = c' then (2 : ℝ) ^ n else 0 := by
    intro c c'
    simp_rw [chi_xor, chi_sum]
    by_cases h : c = c'
    · rw [if_pos ((xor_self_eq c c').mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((xor_self_eq c c').mp h')), if_neg h]
  simp_rw [e]
  simp_rw [Finset.sum_ite_eq]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (fun c hc => if_pos hc), Finset.sum_const, card_weight, nsmul_eq_mul]
    ring
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro c hc
    rw [if_neg]
    intro hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    exact hij (hc.symm.trans hc')

lemma orthonormal {n : ℕ} (i j : ℕ) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n i w * Rk n j w =
      if i = j ∧ i ≤ n then 1 else 0 := by
  by_cases hi : n < i
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero; intro w _
    rw [Rk_big i w hi]; ring
  by_cases hj : n < j
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero; intro w _
    rw [Rk_big j w hj]; ring
  have hci : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (by omega)
  have hcj : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have e : ∀ w, piBin n w * Rk n i w * Rk n j w =
      ((n.choose w : ℝ) * (kraw n i w * kraw n j w)) /
        (2 ^ n * (Real.sqrt (n.choose i) * Real.sqrt (n.choose j))) := by
    intro w
    unfold piBin Rk
    field_simp
  simp_rw [e]
  rw [← Finset.sum_div, kraw_mul_sum]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos ⟨rfl, by omega⟩, Real.mul_self_sqrt hci.le, div_self (by positivity)]
  · rw [if_neg hij, if_neg (fun h => hij h.1), zero_div]

noncomputable def Kpoly (n k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) *
    (descPochhammer ℝ j * (descPochhammer ℝ (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X))

lemma Kpoly_eval (n k w : ℕ) (hw : w ≤ n) : (Kpoly n k).eval (w : ℝ) = kraw n k w := by
  unfold Kpoly kraw
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro j hj
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_comp,
    descPochhammer_eval_eq_descFactorial, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  rw [show ((n : ℝ) - w) = ((n - w : ℕ) : ℝ) by push_cast [Nat.cast_sub hw]; ring,
    descPochhammer_eval_eq_descFactorial]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((k - j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
  field_simp

lemma Kpoly_natDegree (n k : ℕ) : (Kpoly n k).natDegree ≤ k := by
  unfold Kpoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (descPochhammer ℝ j).natDegree = j := descPochhammer_natDegree ℝ j
  have h2 : ((descPochhammer ℝ (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)).natDegree ≤
      k - j := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    rw [descPochhammer_natDegree]
    have : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_; simp
    calc (k - j) * (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≤ (k - j) * 1 :=
          Nat.mul_le_mul_left _ this
      _ = k - j := mul_one _
  simp only [Finset.mem_range] at hj
  omega

end W42K

namespace W42T

lemma H2_cont : Continuous H2 := by
  unfold H2; exact Real.binEntropy_continuous.div_const _

lemma Ibeta_cont : Continuous Ibeta := by
  unfold Ibeta
  exact continuous_const.sub (H2_cont.comp (continuous_const.sub continuous_id))

lemma Ibeta_zero : Ibeta 0 = 0 := by
  unfold Ibeta H2
  rw [sub_zero, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  rw [div_self (Real.log_pos (by norm_num)).ne']; ring

lemma Ibeta_half : Ibeta (1 / 2) = 1 := by
  unfold Ibeta H2
  simp

/-- Properties of `β = I^{-1}(6α + α²)`. -/
lemma betaC_props (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) :
    0 < betaC α ∧ betaC α < 1 / 2 ∧ Ibeta (betaC α) = 6 * α + α ^ 2 := by
  set c := 6 * α + α ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by nlinarith
  set S := {β : ℝ | β ∈ Set.Ico 0 (1 / 2) ∧ Ibeta β ≤ c} with hS
  have hne : S.Nonempty := ⟨0, ⟨⟨le_refl _, by norm_num⟩, by rw [Ibeta_zero]; exact hc0.le⟩⟩
  have hbdd : BddAbove S := ⟨1 / 2, fun x hx => hx.1.2.le⟩
  have hβdef : betaC α = sSup S := rfl
  have hle : betaC α ≤ 1 / 2 := by rw [hβdef]; exact csSup_le hne (fun x hx => hx.1.2.le)
  have hge : 0 ≤ betaC α := by rw [hβdef]; exact le_csSup hbdd ⟨⟨le_refl _, by norm_num⟩,
    by rw [Ibeta_zero]; exact hc0.le⟩
  -- I(β) ≤ c by closedness
  have hIle : Ibeta (betaC α) ≤ c := by
    have hcl : IsClosed {x : ℝ | Ibeta x ≤ c} := isClosed_le Ibeta_cont continuous_const
    have hsub : S ⊆ {x : ℝ | Ibeta x ≤ c} := fun x hx => hx.2
    have hmem := csSup_mem_closure hne hbdd
    have := closure_minimal hsub hcl hmem
    rw [hβdef]; exact this
  have hlt : betaC α < 1 / 2 := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; rw [h, Ibeta_half] at hIle; linarith
  -- I(β) ≥ c by maximality and continuity
  have hIge : c ≤ Ibeta (betaC α) := by
    by_contra hcon
    push_neg at hcon
    have hev : ∀ᶠ y in 𝓝 (betaC α), Ibeta y < c :=
      Ibeta_cont.continuousAt.eventually (gt_mem_nhds hcon)
    obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp hev
    set y := min (betaC α + ε / 2) ((betaC α + 1 / 2) / 2) with hy
    have hy1 : betaC α < y := by
      rw [hy]; apply lt_min <;> linarith
    have hy2 : y < 1 / 2 := by
      rw [hy]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hyd : dist y (betaC α) < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have := min_le_left (betaC α + ε / 2) ((betaC α + 1 / 2) / 2)
      rw [← hy] at this; linarith
    have hyS : y ∈ S := ⟨⟨by linarith, hy2⟩, (hε hyd).le⟩
    have : y ≤ betaC α := by rw [hβdef]; exact le_csSup hbdd hyS
    linarith
  have hpos : 0 < betaC α := by
    rcases lt_or_eq_of_le hge with h | h
    · exact h
    · exfalso; rw [← h, Ibeta_zero] at hIge; linarith
  exact ⟨hpos, hlt, le_antisymm hIle hIge⟩

end W42T

namespace W42T

open L30 W42K

/-- `∑_{w ∈ W} π(w) R_k(w) u(w) = (H c)_k`. -/
lemma win_u_eq (n r : ℕ) (β η : ℝ) (k : Fin (2 * r + 1)) :
    ∑ w ∈ Finset.range (n + 1),
      (if InWindow n β w then piBin n w * Rk n k w * uCorr n r β η w else 0) =
      (Hmat n r β *ᵥ coefC n r β η) k := by
  unfold uCorr Hmat
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  split_ifs
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  · simp

lemma win_R_eq (n : ℕ) (β : ℝ) (k : ℕ) (hk : k ≤ n) :
    ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then piBin n w * Rk n k w else 0) =
      (if k = 0 then 1 else 0) - tailSum n β k := by
  have h := orthonormal (n := n) k 0
  have e : ∀ w ∈ Finset.range (n + 1), piBin n w * Rk n k w * Rk n 0 w = piBin n w * Rk n k w := by
    intro w hw
    have : Rk n 0 w = 1 := by unfold Rk kraw; simp
    rw [this, mul_one]
  rw [Finset.sum_congr rfl e] at h
  have h2 : (if k = 0 ∧ k ≤ n then (1 : ℝ) else 0) = if k = 0 then 1 else 0 := by
    by_cases hk0 : k = 0 <;> simp [hk0, hk]
  rw [h2] at h
  rw [← h]
  unfold tailSum
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro w _
  split_ifs <;> ring

lemma ZW_eq (n : ℕ) (β : ℝ) : ZW n β = 1 - tailSum n β 0 := by
  have h := win_R_eq n β 0 (Nat.zero_le n)
  rw [if_pos rfl] at h
  rw [← h]
  unfold ZW
  apply Finset.sum_congr rfl; intro w _
  have : Rk n 0 w = 1 := by unfold Rk kraw; simp
  rw [this, mul_one]

/-- The moment identities of the Construction 3 weight distribution (Eq. (E13)). -/
lemma q_moment (n r : ℕ) (β η : ℝ) (hr : 2 * r ≤ n) (hdet : IsUnit (Hmat n r β).det)
    (hZ : 0 < ZW n β) (hη1 : η < 1) (k : Fin (2 * r + 1)) :
    ∑ w ∈ Finset.range (n + 1), qWin n r β η w * Rk n k w =
      ((if (k : ℕ) = 0 then 1 else 0) - η * Rk n k 0) / (1 - η) := by
  have hk : (k : ℕ) ≤ n := by have := k.isLt; omega
  have hHc : Hmat n r β *ᵥ coefC n r β η = tailVec n r β + signalVec n r β η := by
    unfold coefC
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have e1 : ∀ w ∈ Finset.range (n + 1), qWin n r β η w * Rk n k w =
      (1 / ZW n β) * ((if InWindow n β w then piBin n w * Rk n k w else 0) +
        (if InWindow n β w then piBin n w * Rk n k w * uCorr n r β η w else 0)) := by
    intro w _
    unfold qWin
    split_ifs
    · field_simp
    · simp
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_add_distrib, win_R_eq n β k hk,
    win_u_eq, hHc]
  simp only [Pi.add_apply, tailVec, signalVec]
  have h1η : (0 : ℝ) < 1 - η := by linarith
  by_cases hk0 : (k : ℕ) = 0
  · simp only [hk0, if_true, add_zero]
    have hR0 : Rk n 0 0 = 1 := by unfold Rk kraw; simp
    rw [hR0, ← ZW_eq]
    field_simp
  · simp only [hk0, if_false]
    field_simp
    ring

/-- The weight distribution `p_w` of Construction 3 (as in `c3Weight`). -/
noncomputable def pW (n r : ℕ) (β η : ℝ) (w : ℕ) : ℝ :=
  if w = 0 then η else (1 - η) * qWin n r β η w

lemma qWin_zero (n r : ℕ) (β η : ℝ) : qWin n r β η 0 = 0 := by
  unfold qWin; rw [if_neg]; intro h; exact absurd h.1 (by norm_num)

lemma p_moment (n r : ℕ) (β η : ℝ) (hr : 2 * r ≤ n) (hdet : IsUnit (Hmat n r β).det)
    (hZ : 0 < ZW n β) (hη1 : η < 1) (k : ℕ) (hk : k ≤ 2 * r) :
    ∑ w ∈ Finset.range (n + 1), pW n r β η w * kraw n k w = if k = 0 then 1 else 0 := by
  have hkn : k ≤ n := by omega
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hsC : 0 < Real.sqrt (n.choose k : ℝ) := Real.sqrt_pos.mpr hC
  have hq := q_moment n r β η hr hdet hZ hη1 ⟨k, by omega⟩
  simp only at hq
  have hK : ∀ w, kraw n k w = Real.sqrt (n.choose k : ℝ) * Rk n k w := by
    intro w; unfold Rk; field_simp
  -- split off w = 0
  rw [Finset.sum_range_succ'] at hq
  rw [Finset.sum_range_succ']
  have e1 : ∀ w ∈ Finset.range n, pW n r β η (w + 1) * kraw n k (w + 1) =
      (1 - η) * Real.sqrt (n.choose k : ℝ) * (qWin n r β η (w + 1) * Rk n k (w + 1)) := by
    intro w _
    unfold pW; rw [if_neg (Nat.succ_ne_zero w), hK]; ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  rw [qWin_zero, zero_mul, add_zero] at hq
  rw [hq]
  unfold pW; rw [if_pos rfl, hK 0]
  have h1η : (1 : ℝ) - η ≠ 0 := by linarith
  by_cases hk0 : k = 0
  · subst hk0
    simp only [if_true, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, one_mul]
    field_simp
    ring
  · simp only [hk0, if_false]
    field_simp
    ring

end W42T

namespace W42T

open L30 W42K

lemma weight_xor_le'' {k : ℕ} (a b : Bits k) : weight (xorB a b) ≤ weight a + weight b := by
  unfold weight xorB
  calc (Finset.univ.filter fun i => xor (a i) (b i) = true).card
      ≤ ((Finset.univ.filter fun i => a i = true) ∪ (Finset.univ.filter fun i => b i = true)).card := by
        apply Finset.card_le_card
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        cases a i <;> cases b i <;> simp
    _ ≤ _ := Finset.card_union_le _ _

lemma dotB_symm' {k : ℕ} (a z : Bits k) : dotB a z = dotB z a := by
  unfold dotB; congr 1; ext i; simp [Bool.and_comm]

lemma kraw_symm (n j w : ℕ) :
    (n.choose j : ℝ) * kraw n w j = (n.choose w : ℝ) * kraw n j w := by
  have h1 : ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = j),
      ∑ z ∈ (Finset.univ.filter fun z : Bits n => weight z = w), (-1 : ℝ) ^ dotB c z =
      (n.choose j : ℝ) * kraw n w j := by
    have e : ∀ c ∈ (Finset.univ.filter fun c : Bits n => weight c = j),
        ∑ z ∈ (Finset.univ.filter fun z : Bits n => weight z = w), (-1 : ℝ) ^ dotB c z = kraw n w j := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp_rw [dotB_symm' c]
      rw [kraw_eq w c, hc]
    rw [Finset.sum_congr rfl e, Finset.sum_const, card_weight, nsmul_eq_mul]
  have h2 : ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = j),
      ∑ z ∈ (Finset.univ.filter fun z : Bits n => weight z = w), (-1 : ℝ) ^ dotB c z =
      (n.choose w : ℝ) * kraw n j w := by
    rw [Finset.sum_comm]
    have e : ∀ z ∈ (Finset.univ.filter fun z : Bits n => weight z = w),
        ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = j), (-1 : ℝ) ^ dotB c z = kraw n j w := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [kraw_eq j z, hz]
    rw [Finset.sum_congr rfl e, Finset.sum_const, card_weight, nsmul_eq_mul]
  rw [← h1, ← h2]

lemma sum_chi_weight (n : ℕ) (d : Bits n) (g : ℕ → ℝ) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB d z * g (weight z) =
      ∑ w ∈ Finset.range (n + 1), g w * kraw n w (weight d) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun z : Bits n => weight z)
    (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le z)))]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), ← Finset.sum_mul,
    mul_comm]
  congr 1
  simp_rw [dotB_symm' d]
  exact kraw_eq w d

noncomputable def stateOf (n : ℕ) (p : ℕ → ℝ) (z : Bits n) : ℂ :=
  (Real.sqrt (p (weight z) / (n.choose (weight z) : ℝ)) : ℂ)

lemma norm_stateOf_sq (n : ℕ) (p : ℕ → ℝ) (hp : ∀ w, 0 ≤ p w) (z : Bits n) :
    ‖stateOf n p z‖ ^ 2 = p (weight z) / (n.choose (weight z) : ℝ) := by
  unfold stateOf
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (hp _) (Nat.cast_nonneg _))]

lemma stateOf_props (n r : ℕ) (p : ℕ → ℝ) (hp : ∀ w, 0 ≤ p w) (hr : 2 * r ≤ n)
    (hmom : ∀ k, k ≤ 2 * r → ∑ w ∈ Finset.range (n + 1), p w * kraw n k w = if k = 0 then 1 else 0) :
    IsUnitVec (stateOf n p) ∧ EOC (stateOf n p) r ∧ matchedPower (stateOf n p) = p 0 := by
  -- generic expectation formula
  have hexp : ∀ d : Bits n, weight d ≤ 2 * r →
      ∑ z : Bits n, (-1 : ℝ) ^ dotB d z * (p (weight z) / (n.choose (weight z) : ℝ)) =
        if weight d = 0 then 1 else 0 := by
    intro d hd
    rw [sum_chi_weight n d (fun w => p w / (n.choose w : ℝ))]
    have hdn : weight d ≤ n := by omega
    have hCd : (0 : ℝ) < n.choose (weight d) := by exact_mod_cast Nat.choose_pos hdn
    have e : ∀ w ∈ Finset.range (n + 1), p w / (n.choose w : ℝ) * kraw n w (weight d) =
        p w * kraw n (weight d) w / (n.choose (weight d) : ℝ) := by
      intro w hw
      have hwn : w ≤ n := by simp at hw; omega
      have hCw : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hwn
      have hs := kraw_symm n (weight d) w
      field_simp
      linear_combination p w * hs
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, hmom (weight d) hd]
    split_ifs with h0
    · rw [h0]; simp
    · simp
  refine ⟨?_, ?_, ?_⟩
  · unfold IsUnitVec
    simp_rw [norm_stateOf_sq n p hp]
    have := hexp (zeroB n) (by simp [weight, zeroB])
    have hw0 : weight (zeroB n) = 0 := by simp [weight, zeroB]
    rw [if_pos hw0] at this
    rw [← this]
    apply Finset.sum_congr rfl; intro z _
    have : dotB (zeroB n) z = 0 := by simp [dotB, zeroB]
    rw [this, pow_zero, one_mul]
  · intro a b ha hb
    have hmul : zStr a * zStr b = zStr (xorB a b) := by
      unfold zStr
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext z
      unfold sgn
      have := chi_xor a b z
      exact_mod_cast this
    rw [hmul]
    have hd : weight (xorB a b) ≤ 2 * r := by
      have := weight_xor_le'' a b
      omega
    have hterm : ∀ z, star (stateOf n p z) * (zStr (xorB a b) *ᵥ stateOf n p) z =
        (((-1 : ℝ) ^ dotB (xorB a b) z * (p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) := by
      intro z
      rw [zStr, Matrix.mulVec_diagonal]
      unfold stateOf sgn
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast
      have : ((Real.sqrt (p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) =
          (((p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hp _) (Nat.cast_nonneg _))]
      push_cast at this
      linear_combination ((-1 : ℂ) ^ dotB (xorB a b) z) * this
    unfold ip
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, hexp _ hd]
    by_cases hab : a = b
    · subst hab
      have : weight (xorB a a) = 0 := by
        rw [weight_zero_iff]; exact (xor_self_eq a a).mpr rfl
      simp [this]
    · have : weight (xorB a b) ≠ 0 := by
        intro h; rw [weight_zero_iff] at h; exact hab ((xor_self_eq a b).mp h)
      simp [this, hab]
  · unfold matchedPower
    rw [norm_stateOf_sq n p hp]
    have hw0 : weight (zeroB n) = 0 := by simp [weight, zeroB]
    rw [hw0]; simp

end W42T

namespace W42T

open L30 W42K

lemma vnormR_eq {ι : Type} [Fintype ι] (v : ι → ℝ) :
    vnormR v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold vnormR
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [Real.norm_eq_abs, sq_abs]

lemma vnormR_add_le {ι : Type} [Fintype ι] (a b : ι → ℝ) :
    vnormR (a + b) ≤ vnormR a + vnormR b := by
  rw [vnormR_eq, vnormR_eq, vnormR_eq, WithLp.toLp_add]
  exact norm_add_le _ _

lemma vnormR_mulVec_le {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    vnormR (M *ᵥ v) ≤ opNormR M * vnormR v := by
  rw [vnormR_eq, vnormR_eq]
  unfold opNormR
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)).le_opNorm
    (WithLp.toLp 2 v : EuclideanSpace ℝ ι)
  rw [LinearMap.coe_toContinuousLinearMap'] at h
  exact h

lemma abs_u_le (n r : ℕ) (β η : ℝ) (w : ℕ) :
    |uCorr n r β η w| ≤ vnormR (coefC n r β η) * Real.sqrt (kappa n (2 * r) w) := by
  unfold uCorr vnormR kappa
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (coefC n r β η) (fun j => Rk n j w)
  have e : ∑ i ∈ Finset.range (2 * r + 1), Rk n i w ^ 2 = ∑ j : Fin (2 * r + 1), Rk n j w ^ 2 :=
    (Fin.sum_univ_eq_sum_range (fun i => Rk n i w ^ 2) (2 * r + 1)).symm
  rw [e, ← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  exact Real.abs_le_sqrt hcs

/-- An admissible `ξ` grows subexponentially. -/
lemma xi_le (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ξ n ≤ (2 : ℝ) ^ (c * n) := by
  obtain ⟨hξ1, hξt⟩ := hξ
  have hl2 : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  filter_upwards [(tendsto_order.1 hξt).2 _ hl2, eventually_ge_atTop 1] with n hn hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hξpos : 0 < ξ n := lt_of_lt_of_le one_pos (hξ1 n)
  rw [div_lt_iff₀ hn'] at hn
  rw [← Real.exp_log hξpos, Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Polynomial times exponential decay is eventually small. -/
lemma poly_exp_small (c : ℝ) (hc : 0 < c) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(c * n)) < 1 / 2 := by
  set q : ℝ := (2 : ℝ) ^ (-c) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rw [abs_of_pos hq0]; exact hq1)
  have ht2 : Tendsto (fun n : ℕ => 4 * K * ((n : ℝ) ^ 2 * q ^ n)) atTop (𝓝 0) := by
    have := ht.const_mul (4 * K); simpa using this
  filter_upwards [(tendsto_order.1 ht2).2 (1 / 2) (by norm_num), eventually_ge_atTop 1] with n hn hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hqn : (2 : ℝ) ^ (-(c * n)) = q ^ n := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [hqn]
  have hqn0 : 0 ≤ q ^ n := by positivity
  have h1 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  calc K * ((n : ℝ) + 1) ^ 2 * q ^ n ≤ K * (4 * (n : ℝ) ^ 2) * q ^ n := by
        apply mul_le_mul_of_nonneg_right _ hqn0
        exact mul_le_mul_of_nonneg_left h1 hK.le
    _ = 4 * K * ((n : ℝ) ^ 2 * q ^ n) := by ring
    _ < 1 / 2 := hn

end W42T

namespace W42T

open L30 W42K

lemma u_bound (n : ℕ) (hn1 : 1 ≤ n) (α β η : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 4) (hβ0 : 0 < β)
    (hβ1 : β < 1 / 2) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hop : opNormR (Hmat n (Nat.floor (α * n)) β)⁻¹ ≤ 2) (w : ℕ) (hw : InWindow n β w) :
    |uCorr n (Nat.floor (α * n)) β η w| ≤
      2 * (2 * Real.sqrt (α * n) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β / 2)) +
        2 * η * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2)) *
      (((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (Ibeta β / 3 + α))) := by
  set r := Nat.floor (α * n) with hr
  obtain ⟨-, he, hs⟩ := lemma_30 n hn1 α β hα0 hβ0 hβ1
  have hs' := hs η hα1 hη0 hη1
  have hk := lemma_31 n α β hα0 hβ0 hβ1 w hw
  have hcb : vnormR (coefC n r β η) ≤
      2 * (2 * Real.sqrt (α * n) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β / 2)) +
        2 * η * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2)) := by
    unfold coefC
    refine (vnormR_mulVec_le _ _).trans ?_
    have hb := vnormR_add_le (tailVec n r β) (signalVec n r β η)
    have hb0 : 0 ≤ vnormR (tailVec n r β + signalVec n r β η) := Real.sqrt_nonneg _
    calc opNormR (Hmat n r β)⁻¹ * vnormR (tailVec n r β + signalVec n r β η)
        ≤ 2 * vnormR (tailVec n r β + signalVec n r β η) :=
          mul_le_mul_of_nonneg_right hop hb0
      _ ≤ _ := by linarith
  have hsk : Real.sqrt (kappa n (2 * r) w) ≤
      ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (Ibeta β / 3 + α)) := by
    have e : ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (Ibeta β / 3 + α)) =
        Real.sqrt (((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (2 * Ibeta β / 3 + 2 * α))) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)]
      congr 2 <;> ring
    rw [e]
    exact Real.sqrt_le_sqrt hk
  refine (abs_u_le n r β η w).trans ?_
  exact mul_le_mul hcb hsk (Real.sqrt_nonneg _) (by positivity)

/-- The exponent bookkeeping: the bound of `u_bound` is eventually below one. -/
lemma bound_small (n : ℕ) (α ξn : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (hξ1 : 1 ≤ ξn)
    (I : ℝ) (hI : I = 6 * α + α ^ 2)
    (hξ : ξn ≤ (2 : ℝ) ^ (α ^ 2 / 12 * n))
    (hsmall : 8 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(α ^ 2 / 12 * n)) < 1 / 2) :
    2 * (2 * Real.sqrt (α * n) * (2 : ℝ) ^ (-((n : ℝ) * I / 2)) +
        2 * (ξn * (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α)))) * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2)) *
      (((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (I / 3 + α))) < 1 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h32 := lemma_32 α hα0 hα1
  set c := α ^ 2 / 12 with hc
  have hc0 : 0 < c := by positivity
  -- (n+1)^{1/3} ≤ n+1 and √(αn) ≤ n+1
  have hcube : ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) + 1 :=
    Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hsq : Real.sqrt (α * n) ≤ (n : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  -- term 1
  have hT1 : Real.sqrt (α * n) * (2 : ℝ) ^ (-((n : ℝ) * I / 2)) *
      (((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (I / 3 + α))) ≤
      ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(c * n)) := by
    have e : (2 : ℝ) ^ (-((n : ℝ) * I / 2)) * (2 : ℝ) ^ ((n : ℝ) * (I / 3 + α)) =
        (2 : ℝ) ^ (-((n : ℝ) * (α ^ 2 / 6))) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hI]; ring
    have h2 : (2 : ℝ) ^ (-((n : ℝ) * (α ^ 2 / 6))) ≤ (2 : ℝ) ^ (-(c * n)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hc]; nlinarith
    calc Real.sqrt (α * n) * (2 : ℝ) ^ (-((n : ℝ) * I / 2)) *
          (((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (I / 3 + α)))
        = Real.sqrt (α * n) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) *
            ((2 : ℝ) ^ (-((n : ℝ) * I / 2)) * (2 : ℝ) ^ ((n : ℝ) * (I / 3 + α))) := by ring
      _ = Real.sqrt (α * n) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (-((n : ℝ) * (α ^ 2 / 6))) := by
          rw [e]
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) * (2 : ℝ) ^ (-(c * n)) := by
          apply mul_le_mul (mul_le_mul hsq hcube (by positivity) (by positivity)) h2
            (by positivity) (by positivity)
      _ = ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(c * n)) := by ring
  -- term 2
  have hT2 : ξn * (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α))) * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2) *
      (((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (I / 3 + α))) ≤
      ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(c * n)) := by
    have e : (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α))) * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2) *
        (2 : ℝ) ^ ((n : ℝ) * (I / 3 + α)) =
        (2 : ℝ) ^ (-((n : ℝ) * (H2 α - α - H2 (2 * α) / 2 - α ^ 2 / 3))) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; rw [hI]; ring
    have h2 : (2 : ℝ) ^ (-((n : ℝ) * (H2 α - α - H2 (2 * α) / 2 - α ^ 2 / 3))) ≤
        (2 : ℝ) ^ (-(2 * c * n)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hc]; nlinarith
    have h3 : ξn * (2 : ℝ) ^ (-(2 * c * n)) ≤ (2 : ℝ) ^ (-(c * n)) := by
      calc ξn * (2 : ℝ) ^ (-(2 * c * n)) ≤ (2 : ℝ) ^ (c * n) * (2 : ℝ) ^ (-(2 * c * n)) :=
            mul_le_mul_of_nonneg_right hξ (by positivity)
        _ = (2 : ℝ) ^ (-(c * n)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hξ0 : 0 ≤ ξn := by linarith
    calc ξn * (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α))) * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2) *
          (((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (I / 3 + α)))
        = ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * (ξn * ((2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α))) *
            (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2) * (2 : ℝ) ^ ((n : ℝ) * (I / 3 + α)))) := by ring
      _ = ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) *
            (ξn * (2 : ℝ) ^ (-((n : ℝ) * (H2 α - α - H2 (2 * α) / 2 - α ^ 2 / 3)))) := by rw [e]
      _ ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (-(c * n)) := by
          apply mul_le_mul hcube ((mul_le_mul_of_nonneg_left h2 hξ0).trans h3) (by positivity)
            (by positivity)
      _ ≤ ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(c * n)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
  nlinarith [hT1, hT2]

end W42T

namespace W42T

open L30 W42K

lemma H2_nonneg' (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : 0 ≤ H2 α := by
  unfold H2
  exact div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_pos (by norm_num)).le

/-- All large-`n` facts about Construction 3 used in Theorem 6 and Lemma 34. -/
lemma facts6 (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ 2 / α ≤ (n : ℝ) ∧ 2 * Nat.floor (α * n) ≤ n ∧
      IsUnit (Hmat n (Nat.floor (α * n)) (betaC α)).det ∧
      opNormR (Hmat n (Nat.floor (α * n)) (betaC α))⁻¹ ≤ 2 ∧
      0 ≤ eta3 n α ξ ∧ eta3 n α ξ ≤ 1 / 2 ∧ 1 / 2 ≤ ZW n (betaC α) ∧
      (∀ w, 0 ≤ pW n (Nat.floor (α * n)) (betaC α) (eta3 n α ξ) w) := by
  obtain ⟨hβ0, hβ1, hIβ⟩ := betaC_props α hα0 hα1
  have hI6 : 6 * α < Ibeta (betaC α) := by rw [hIβ]; nlinarith
  have hIpos : 0 < Ibeta (betaC α) := by linarith
  obtain ⟨n29, h29⟩ := lemma_29 α (betaC α) hα0 hβ0 hβ1 hI6
  have hξev := xi_le ξ hξ (α ^ 2 / 12) (by positivity)
  have hpe := poly_exp_small (α ^ 2 / 12) (by positivity) 8 (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hξev.and hpe)
  refine ⟨max (max N n29) (max (Nat.ceil (2 / Ibeta (betaC α))) (Nat.ceil (2 / α))) + 1,
    fun n hn => ?_⟩
  have hnN : N ≤ n := by omega
  have hn29 : n29 ≤ n := by omega
  have hnI : 2 / Ibeta (betaC α) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 / Ibeta (betaC α)) ≤ n by omega))
  have hnα : 2 / α ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 / α) ≤ n by omega))
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hξn, hsm⟩ := hN n hnN
  obtain ⟨hdet, hop⟩ := h29 n hn29
  have hξ1 := hξ.1 n
  have hr : 2 * Nat.floor (α * n) ≤ n := by
    have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ α * n)
    have : (2 * Nat.floor (α * n) : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hη0 : 0 ≤ eta3 n α ξ := by
    unfold eta3; have : (0 : ℝ) < ξ n := by linarith
    positivity
  have hH0 := H2_nonneg' α hα0.le (by linarith)
  have hαn : 2 ≤ α * n := by rw [div_le_iff₀ hα0] at hnα; linarith
  have hη12 : eta3 n α ξ ≤ 1 / 2 := by
    unfold eta3
    calc ξ n * (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α)))
        ≤ (2 : ℝ) ^ (α ^ 2 / 12 * n) * (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α))) :=
          mul_le_mul_of_nonneg_right hξn (by positivity)
      _ = (2 : ℝ) ^ (α ^ 2 / 12 * n - (n : ℝ) * (H2 α + 2 * α)) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hZ : 1 / 2 ≤ ZW n (betaC α) := by
    rw [ZW_eq]
    have ht := tail_mass n hn1 (betaC α) hβ0 hβ1
    have e : tailSum n (betaC α) 0 =
        ∑ w ∈ Finset.range (n + 1), (if InWindow n (betaC α) w then 0 else piBin n w) := by
      unfold tailSum
      apply Finset.sum_congr rfl; intro w _
      have : Rk n 0 w = 1 := by unfold Rk kraw; simp
      rw [this, mul_one]
    rw [e]
    have h3 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    have h4 : ∑ w ∈ Finset.range (n + 1), (if InWindow n (betaC α) w then 0 else piBin n w) ≤ 1 / 2 :=
      calc _ ≤ 2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta (betaC α))) := ht
        _ ≤ 2 * (2 : ℝ) ^ (-2 : ℝ) := by
            have h2 : (2 : ℝ) ^ (-((n : ℝ) * Ibeta (betaC α))) ≤ (2 : ℝ) ^ (-2 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              rw [div_le_iff₀ hIpos] at hnI
              linarith
            linarith
        _ = 1 / 2 := by rw [h3]; norm_num
    linarith
  have hu : ∀ w, InWindow n (betaC α) w →
      |uCorr n (Nat.floor (α * n)) (betaC α) (eta3 n α ξ) w| < 1 := by
    intro w hw
    have hb := u_bound n hn1 α (betaC α) (eta3 n α ξ) hα0 (by linarith) hβ0 hβ1 hη0 hη12 hop w hw
    have hs := bound_small n α (ξ n) hα0 (by linarith) hξ1 (Ibeta (betaC α)) hIβ hξn hsm
    unfold eta3 at hb
    exact lt_of_le_of_lt hb hs
  have hp : ∀ w, 0 ≤ pW n (Nat.floor (α * n)) (betaC α) (eta3 n α ξ) w := by
    intro w
    unfold pW
    split_ifs
    · exact hη0
    · apply mul_nonneg (by linarith)
      unfold qWin
      split_ifs with hW
      · have h1 := abs_lt.mp (hu w hW)
        have h2 : 0 ≤ 1 + uCorr n (Nat.floor (α * n)) (betaC α) (eta3 n α ξ) w := by linarith
        have h3 : 0 ≤ piBin n w := by unfold piBin; positivity
        exact mul_nonneg (div_nonneg h3 (by linarith)) h2
      · exact le_rfl
  exact ⟨hn1, hnα, hr, hdet, hop, hη0, hη12, hZ, hp⟩

end W42T

namespace W42T

open L30 W42K

lemma norm_sq_coef (n r : ℕ) (hr : 2 * r ≤ n) (c : Fin (2 * r + 1) → ℝ) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * (∑ j, c j * Rk n j w) ^ 2 = ∑ j, c j ^ 2 := by
  have e : ∀ w, piBin n w * (∑ j : Fin (2 * r + 1), c j * Rk n j w) ^ 2 =
      ∑ k : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), c k * c j * (piBin n w * Rk n k w * Rk n j w) := by
    intro w
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range (n + 1)) (t := (Finset.univ : Finset (Fin (2 * r + 1))))]
  simp_rw [← Finset.mul_sum, orthonormal]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_eq_single k]
  · have hk : (k : ℕ) ≤ n := by have := k.isLt; omega
    rw [if_pos ⟨rfl, hk⟩]; ring
  · intro j _ hjk
    rw [if_neg (fun h => hjk (Fin.ext h.1.symm))]; ring
  · simp

lemma expect_formula (n : ℕ) (p : ℕ → ℝ) (hp : ∀ w, 0 ≤ p w) (d : Bits n) (hd : weight d ≤ n) :
    ip (stateOf n p) (zStr d *ᵥ stateOf n p) =
      ((∑ w ∈ Finset.range (n + 1), p w * kraw n (weight d) w / (n.choose (weight d) : ℝ) : ℝ) : ℂ) := by
  have hterm : ∀ z, star (stateOf n p z) * (zStr d *ᵥ stateOf n p) z =
      (((-1 : ℝ) ^ dotB d z * (p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) := by
    intro z
    rw [zStr, Matrix.mulVec_diagonal]
    unfold stateOf sgn
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    have : ((Real.sqrt (p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) =
        (((p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hp _) (Nat.cast_nonneg _))]
    push_cast at this
    linear_combination ((-1 : ℂ) ^ dotB d z) * this
  unfold ip
  simp_rw [hterm]
  rw [← Complex.ofReal_sum]
  congr 1
  rw [sum_chi_weight n d (fun w => p w / (n.choose w : ℝ))]
  have hCd : (0 : ℝ) < n.choose (weight d) := by exact_mod_cast Nat.choose_pos hd
  apply Finset.sum_congr rfl; intro w hw
  have hwn : w ≤ n := by simp at hw; omega
  have hCw : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hwn
  have hs := kraw_symm n (weight d) w
  field_simp
  linear_combination p w * hs

lemma high_sum_bound (n r : ℕ) (β η : ℝ) (hr : 2 * r ≤ n) (hdet : IsUnit (Hmat n r β).det)
    (hZ : 1 / 2 ≤ ZW n β) (k : ℕ) (hk1 : 2 * r < k) (hkn : k ≤ n) :
    |∑ w ∈ Finset.range (n + 1), qWin n r β η w * Rk n k w| ≤
      2 * (|tailSum n β k| + vnormR (coefC n r β η)) := by
  set c := coefC n r β η with hc
  have hZpos : 0 < ZW n β := by linarith
  have e1 : ∀ w ∈ Finset.range (n + 1), qWin n r β η w * Rk n k w =
      (1 / ZW n β) * ((if InWindow n β w then piBin n w * Rk n k w else 0) +
        (if InWindow n β w then piBin n w * Rk n k w * uCorr n r β η w else 0)) := by
    intro w _
    unfold qWin
    split_ifs
    · field_simp
    · simp
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_add_distrib,
    win_R_eq n β k hkn, if_neg (by omega)]
  -- the full sum of π R_k u vanishes
  have hfull : ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n k w * uCorr n r β η w = 0 := by
    unfold uCorr
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    have : ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n k w * (coefC n r β η j * Rk n j w) =
        coefC n r β η j * ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n k w * Rk n j w := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
    rw [this, orthonormal, if_neg]
    · ring
    · intro h; have := j.isLt; omega
  have hsplit : ∑ w ∈ Finset.range (n + 1),
      (if InWindow n β w then piBin n w * Rk n k w * uCorr n r β η w else 0) =
      -∑ w ∈ Finset.range (n + 1),
        (if InWindow n β w then 0 else piBin n w * Rk n k w * uCorr n r β η w) := by
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
    have hs : ∑ w ∈ Finset.range (n + 1),
        ((if InWindow n β w then piBin n w * Rk n k w * uCorr n r β η w else 0) +
          (if InWindow n β w then 0 else piBin n w * Rk n k w * uCorr n r β η w)) =
        ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n k w * uCorr n r β η w := by
      apply Finset.sum_congr rfl; intro w _
      split_ifs <;> ring
    rw [hs, hfull]
  -- Cauchy–Schwarz on the tail
  have hcs : |∑ w ∈ Finset.range (n + 1),
      (if InWindow n β w then 0 else piBin n w * Rk n k w * uCorr n r β η w)| ≤ vnormR c := by
    have hpi : ∀ w, 0 ≤ piBin n w := by intro w; unfold piBin; positivity
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
      (fun w => if InWindow n β w then 0 else Real.sqrt (piBin n w) * Rk n k w)
      (fun w => if InWindow n β w then 0 else Real.sqrt (piBin n w) * uCorr n r β η w)
    have ef : ∀ w, (if InWindow n β w then 0 else Real.sqrt (piBin n w) * Rk n k w) *
        (if InWindow n β w then 0 else Real.sqrt (piBin n w) * uCorr n r β η w) =
        (if InWindow n β w then 0 else piBin n w * Rk n k w * uCorr n r β η w) := by
      intro w
      split_ifs
      · ring
      · have := Real.mul_self_sqrt (hpi w)
        linear_combination (Rk n k w * uCorr n r β η w) * this
    simp_rw [ef] at h
    have h1 : ∑ w ∈ Finset.range (n + 1),
        (if InWindow n β w then 0 else Real.sqrt (piBin n w) * Rk n k w) ^ 2 ≤ 1 := by
      calc _ ≤ ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n k w * Rk n k w := by
            apply Finset.sum_le_sum; intro w _
            split_ifs
            · have : 0 ≤ piBin n w * Rk n k w * Rk n k w := by
                rw [mul_assoc]; exact mul_nonneg (hpi w) (mul_self_nonneg _)
              simpa using this
            · rw [mul_pow, Real.sq_sqrt (hpi w)]; ring_nf; exact le_refl _
        _ = 1 := by rw [orthonormal, if_pos ⟨rfl, hkn⟩]
    have h2 : ∑ w ∈ Finset.range (n + 1),
        (if InWindow n β w then 0 else Real.sqrt (piBin n w) * uCorr n r β η w) ^ 2 ≤ ∑ j, c j ^ 2 := by
      calc _ ≤ ∑ w ∈ Finset.range (n + 1), piBin n w * (∑ j, c j * Rk n j w) ^ 2 := by
            apply Finset.sum_le_sum; intro w _
            split_ifs
            · have : 0 ≤ piBin n w * (∑ j, c j * Rk n j w) ^ 2 := mul_nonneg (hpi w) (sq_nonneg _)
              simpa using this
            · rw [mul_pow, Real.sq_sqrt (hpi w)]; unfold uCorr; rw [hc]
        _ = ∑ j, c j ^ 2 := norm_sq_coef n r hr c
    have h3 : (∑ w ∈ Finset.range (n + 1),
        (if InWindow n β w then 0 else piBin n w * Rk n k w * uCorr n r β η w)) ^ 2 ≤ ∑ j, c j ^ 2 := by
      calc _ ≤ _ := h
        _ ≤ 1 * ∑ j, c j ^ 2 := mul_le_mul h1 h2 (Finset.sum_nonneg fun w _ => sq_nonneg _) (by norm_num)
        _ = _ := one_mul _
    unfold vnormR
    exact Real.abs_le_sqrt h3
  rw [hsplit]
  have hvc : 0 ≤ vnormR c := Real.sqrt_nonneg _
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ZW n β)]
  have hinv : 1 / ZW n β ≤ 2 := by rw [div_le_iff₀ hZpos]; linarith
  have habs : |(0 - tailSum n β k) + -∑ w ∈ Finset.range (n + 1),
      (if InWindow n β w then 0 else piBin n w * Rk n k w * uCorr n r β η w)| ≤
      |tailSum n β k| + vnormR c := by
    calc _ ≤ |0 - tailSum n β k| + |-∑ w ∈ Finset.range (n + 1),
          (if InWindow n β w then 0 else piBin n w * Rk n k w * uCorr n r β η w)| := abs_add_le _ _
      _ ≤ |tailSum n β k| + vnormR c := by
          rw [zero_sub, abs_neg, abs_neg]; linarith
  have h0 : 0 ≤ |(0 - tailSum n β k) + -∑ w ∈ Finset.range (n + 1),
      (if InWindow n β w then 0 else piBin n w * Rk n k w * uCorr n r β η w)| := abs_nonneg _
  calc 1 / ZW n β * |(0 - tailSum n β k) + -∑ w ∈ Finset.range (n + 1),
        (if InWindow n β w then 0 else piBin n w * Rk n k w * uCorr n r β η w)|
      ≤ 2 * (|tailSum n β k| + vnormR c) := mul_le_mul hinv habs h0 (by norm_num)

end W42T

namespace W42T

open L30 W42K

lemma binom_bound (n : ℕ) (hn1 : 1 ≤ n) (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4)
    (hnα : 2 / α ≤ (n : ℝ)) (k : ℕ) (hk1 : 2 * Nat.floor (α * n) < k)
    (hk2 : k ≤ n - 2 * Nat.floor (α * n)) :
    1 / Real.sqrt (n.choose k : ℝ) ≤
      (1 - α) / α * Real.sqrt ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) * H2 (2 * α) / 2)) := by
  set r := Nat.floor (α * n) with hrdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hrα : (r : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have hkn : k ≤ n := by omega
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have h4 := (lemma_4 n hn1).1 k hkn
  -- entropy comparison H(k/n) ≥ H(2r/n)
  set x := 2 * (r : ℝ) / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx12 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hn0]; nlinarith
  have hxk : x ≤ (k : ℝ) / n := by
    rw [hx]; apply div_le_div_of_nonneg_right _ hn0.le
    have : (2 * r : ℕ) ≤ k := by omega
    exact_mod_cast this
  have hxk2 : (k : ℝ) / n ≤ 1 - x := by
    rw [hx, div_le_iff₀ hn0]
    have : (k : ℝ) ≤ n - 2 * r := by
      have h1 : k + 2 * r ≤ n := by omega
      have : ((k + 2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
      push_cast at this; linarith
    have e : (1 - 2 * (r : ℝ) / n) * n = n - 2 * r := by field_simp
    rw [e]; exact this
  have hH : H2 x ≤ H2 ((k : ℝ) / n) := by
    unfold H2
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
    have hmono := Real.binEntropy_strictMonoOn.monotoneOn
    rcases le_total ((k : ℝ) / n) (1 / 2) with hle | hle
    · apply hmono
      · constructor <;> norm_num <;> linarith
      · constructor <;> norm_num <;> linarith
      · exact hxk
    · rw [← Real.binEntropy_one_sub ((k : ℝ) / n)]
      apply hmono
      · constructor <;> norm_num <;> linarith
      · constructor <;> norm_num <;> linarith
      · linarith
  have h5 := (lemma_5).2 α hα0 hα1 n hnα
  rw [← hrdef] at h5
  set A := (1 - α) / α with hA
  have hA0 : 0 < A := by rw [hA]; apply div_pos <;> linarith
  -- C ≥ 2^{n H(2α)} / (A² (n+1))
  have hCge : (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α)) / (A ^ 2 * ((n : ℝ) + 1)) ≤ n.choose k := by
    have h6 : (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α)) ≤ A ^ 2 * (2 : ℝ) ^ ((n : ℝ) * H2 x) := by
      have e : (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α)) =
          (2 : ℝ) ^ ((n : ℝ) * (H2 (2 * α) - H2 x)) * (2 : ℝ) ^ ((n : ℝ) * H2 x) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    have h7 : (2 : ℝ) ^ ((n : ℝ) * H2 x) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 ((k : ℝ) / n)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hH hn0.le)
    rw [div_le_iff₀ (by positivity)]
    have h8 : (2 : ℝ) ^ ((n : ℝ) * H2 ((k : ℝ) / n)) ≤ (n.choose k : ℝ) * ((n : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity)] at h4; exact h4
    calc (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α)) ≤ A ^ 2 * (2 : ℝ) ^ ((n : ℝ) * H2 x) := h6
      _ ≤ A ^ 2 * ((n.choose k : ℝ) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (h7.trans h8) (by positivity)
      _ = (n.choose k : ℝ) * (A ^ 2 * ((n : ℝ) + 1)) := by ring
  -- take square roots
  have hsq : Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * H2 (2 * α)) / (A ^ 2 * ((n : ℝ) + 1))) ≤
      Real.sqrt (n.choose k : ℝ) := Real.sqrt_le_sqrt hCge
  have e1 : Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * H2 (2 * α)) / (A ^ 2 * ((n : ℝ) + 1))) =
      (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2) / (A * Real.sqrt ((n : ℝ) + 1)) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hA0.le,
      sqrt_two_rpow]
  rw [e1] at hsq
  have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2) / (A * Real.sqrt ((n : ℝ) + 1)) := by
    positivity
  calc 1 / Real.sqrt (n.choose k : ℝ)
      ≤ 1 / ((2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2) / (A * Real.sqrt ((n : ℝ) + 1))) :=
        one_div_le_one_div_of_le hpos hsq
    _ = A * Real.sqrt ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) * H2 (2 * α) / 2)) := by
        rw [Real.rpow_neg (by norm_num)]; field_simp

end W42T

namespace W42T

open L30 W42K

lemma real_expect (n r : ℕ) (β η : ℝ) (k : ℕ) (hkn : k ≤ n) :
    ∑ w ∈ Finset.range (n + 1), pW n r β η w * kraw n k w / (n.choose k : ℝ) =
      η + (1 - η) / Real.sqrt (n.choose k : ℝ) *
        ∑ w ∈ Finset.range (n + 1), qWin n r β η w * Rk n k w := by
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hsC : 0 < Real.sqrt (n.choose k : ℝ) := Real.sqrt_pos.mpr hC
  have hK : ∀ w, kraw n k w = Real.sqrt (n.choose k : ℝ) * Rk n k w := by
    intro w; unfold Rk; field_simp
  rw [← Finset.sum_div, Finset.sum_range_succ', Finset.sum_range_succ' (fun w => qWin n r β η w * Rk n k w),
    qWin_zero, zero_mul, add_zero]
  have e1 : ∀ w ∈ Finset.range n, pW n r β η (w + 1) * kraw n k (w + 1) =
      (1 - η) * Real.sqrt (n.choose k : ℝ) * (qWin n r β η (w + 1) * Rk n k (w + 1)) := by
    intro w _
    unfold pW; rw [if_neg (Nat.succ_ne_zero w), hK]; ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  unfold pW; rw [if_pos rfl, kraw_zero]
  have hsq : Real.sqrt (n.choose k : ℝ) * Real.sqrt (n.choose k : ℝ) = n.choose k :=
    Real.mul_self_sqrt hC.le
  have key : ∀ (s Q η : ℝ), 0 < s →
      ((1 - η) * s * Q + η * (s * s)) / (s * s) = η + (1 - η) / s * Q := by
    intro s Q η hs; field_simp; ring
  have := key (Real.sqrt (n.choose k : ℝ))
    (∑ x ∈ Finset.range n, qWin n r β η (x + 1) * Rk n k (x + 1)) η hsC
  rw [hsq] at this
  exact this

theorem main34 (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ e : Bits n, 2 * Nat.floor (α * n) < weight e →
      weight e ≤ n - 2 * Nat.floor (α * n) →
        ‖ip (c3Seed n α ξ) (zStr e *ᵥ c3Seed n α ξ)‖ ≤
          (ξ n + (1 - α) / α * Real.sqrt (n + 1) *
            (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n) + 8 * ξ n)) *
          (2 : ℝ) ^ (-((n : ℝ) * (3 * α + α ^ 2 / 2 + H2 (2 * α) / 2))) := by
  obtain ⟨hβ0, hβ1, hIβ⟩ := betaC_props α hα0 hα1
  obtain ⟨n₀, hf⟩ := facts6 α hα0 hα1 ξ hξ
  refine ⟨n₀, fun n hn e he1 he2 => ?_⟩
  obtain ⟨hn1, hnα, hr, hdet, hop, hη0, hη12, hZ, hp⟩ := hf n hn
  have hkn : weight e ≤ n := by omega
  have hk1 : 1 ≤ weight e := by omega
  have hseed : c3Seed n α ξ = stateOf n (pW n (Nat.floor (α * n)) (betaC α) (eta3 n α ξ)) := rfl
  rw [hseed, expect_formula n _ hp e hkn, Complex.norm_real, Real.norm_eq_abs,
    real_expect n _ _ _ _ hkn]
  set k := weight e with hk
  set S := ∑ w ∈ Finset.range (n + 1),
    qWin n (Nat.floor (α * n)) (betaC α) (eta3 n α ξ) w * Rk n k w with hS
  set η := eta3 n α ξ with hη
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hsC : 0 < Real.sqrt (n.choose k : ℝ) := Real.sqrt_pos.mpr hC
  -- |S| bound
  have hSb := high_sum_bound n (Nat.floor (α * n)) (betaC α) η hr hdet hZ k he1 hkn
  rw [← hS] at hSb
  obtain ⟨he30, hev, hsv⟩ := lemma_30 n hn1 α (betaC α) hα0 hβ0 hβ1
  have hek := he30 k hk1 hkn
  have hsv' := hsv η (by linarith) hη0 hη12
  have hcb : vnormR (coefC n (Nat.floor (α * n)) (betaC α) η) ≤
      2 * (2 * Real.sqrt (α * n) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta (betaC α) / 2)) +
        2 * η * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2)) := by
    unfold coefC
    refine (vnormR_mulVec_le _ _).trans ?_
    have hb := vnormR_add_le (tailVec n (Nat.floor (α * n)) (betaC α))
      (signalVec n (Nat.floor (α * n)) (betaC α) η)
    have hb0 : 0 ≤ vnormR (tailVec n (Nat.floor (α * n)) (betaC α) +
      signalVec n (Nat.floor (α * n)) (betaC α) η) := Real.sqrt_nonneg _
    calc _ ≤ 2 * vnormR (tailVec n (Nat.floor (α * n)) (betaC α) +
          signalVec n (Nat.floor (α * n)) (betaC α) η) := mul_le_mul_of_nonneg_right hop hb0
      _ ≤ _ := by linarith
  -- binomial prefactor
  have hbin := binom_bound n hn1 α hα0 (by linarith) hnα k he1 he2
  set A := (1 - α) / α with hA
  have hA0 : 0 < A := by rw [hA]; apply div_pos <;> linarith
  set T := 3 * α + α ^ 2 / 2 + H2 (2 * α) / 2 with hT
  -- η ≤ ξ 2^{-nT}
  have h32 := lemma_32 α hα0 (by linarith)
  have hηT : η ≤ ξ n * (2 : ℝ) ^ (-((n : ℝ) * T)) := by
    rw [hη]; unfold eta3
    apply mul_le_mul_of_nonneg_left _ (by linarith [hξ.1 n])
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hT]; nlinarith
  -- exponent identities
  have hexp1 : (2 : ℝ) ^ (-((n : ℝ) * H2 (2 * α) / 2)) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta (betaC α) / 2)) =
      (2 : ℝ) ^ (-((n : ℝ) * T)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hT, hIβ]; ring
  have hexp2 : (2 : ℝ) ^ (-((n : ℝ) * H2 (2 * α) / 2)) * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  -- combine
  have h1η : |1 - η| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hmain : |η + (1 - η) / Real.sqrt (n.choose k : ℝ) * S| ≤
      η + 1 / Real.sqrt (n.choose k : ℝ) * |S| := by
    calc _ ≤ |η| + |(1 - η) / Real.sqrt (n.choose k : ℝ) * S| := abs_add_le _ _
      _ = η + |1 - η| / Real.sqrt (n.choose k : ℝ) * |S| := by
          rw [abs_of_nonneg hη0, abs_mul, abs_div, abs_of_pos hsC]
      _ ≤ η + 1 / Real.sqrt (n.choose k : ℝ) * |S| := by
          have : |1 - η| / Real.sqrt (n.choose k : ℝ) ≤ 1 / Real.sqrt (n.choose k : ℝ) :=
            div_le_div_of_nonneg_right h1η hsC.le
          nlinarith [abs_nonneg S]
  have hS2 : |S| ≤ (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n)) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta (betaC α) / 2)) +
      8 * η * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2) := by
    calc |S| ≤ 2 * (|tailSum n (betaC α) k| + vnormR (coefC n (Nat.floor (α * n)) (betaC α) η)) := hSb
      _ ≤ 2 * (Real.sqrt 2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta (betaC α) / 2)) +
            2 * (2 * Real.sqrt (α * n) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta (betaC α) / 2)) +
              2 * η * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2))) := by linarith
      _ = _ := by ring
  have hP0 : 0 ≤ 1 / Real.sqrt (n.choose k : ℝ) := by positivity
  calc |η + (1 - η) / Real.sqrt (n.choose k : ℝ) * S|
      ≤ η + 1 / Real.sqrt (n.choose k : ℝ) * |S| := hmain
    _ ≤ η + (A * Real.sqrt ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) * H2 (2 * α) / 2))) *
          ((2 * Real.sqrt 2 + 8 * Real.sqrt (α * n)) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta (betaC α) / 2)) +
            8 * η * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2)) := by
        have := mul_le_mul hbin hS2 (abs_nonneg S) (by positivity)
        linarith
    _ = η + A * Real.sqrt ((n : ℝ) + 1) * (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n)) *
          ((2 : ℝ) ^ (-((n : ℝ) * H2 (2 * α) / 2)) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta (betaC α) / 2))) +
        A * Real.sqrt ((n : ℝ) + 1) * 8 * η *
          ((2 : ℝ) ^ (-((n : ℝ) * H2 (2 * α) / 2)) * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2)) := by ring
    _ = η + A * Real.sqrt ((n : ℝ) + 1) * (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n)) *
          (2 : ℝ) ^ (-((n : ℝ) * T)) + A * Real.sqrt ((n : ℝ) + 1) * 8 * η := by
        rw [hexp1, hexp2, mul_one]
    _ ≤ ξ n * (2 : ℝ) ^ (-((n : ℝ) * T)) + A * Real.sqrt ((n : ℝ) + 1) *
          (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n)) * (2 : ℝ) ^ (-((n : ℝ) * T)) +
          A * Real.sqrt ((n : ℝ) + 1) * 8 * (ξ n * (2 : ℝ) ^ (-((n : ℝ) * T))) := by
        have h8 : 0 ≤ A * Real.sqrt ((n : ℝ) + 1) * 8 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hηT h8]
    _ = (ξ n + A * Real.sqrt ((n : ℝ) + 1) * (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n) + 8 * ξ n)) *
          (2 : ℝ) ^ (-((n : ℝ) * T)) := by ring

end W42T

/-- **Lemma 34** (Expectation of high-weight `Z` strings under Construction 3; arXiv:2609.31596v1,
Lemma 34, p. 78). For any constant `α ∈ (0, 0.16]`, any function `ξ(n) ≥ 1` with `log ξ(n) = o(n)`,
and all sufficiently large `n`, the seed state of Theorem 6 satisfies, for every `e` with
`2r < |e| ≤ n − 2r`,
`|⟨Θ_s|Z^e|Θ_s⟩| ≤ (ξ(n) + ((1−α)/α)√(n+1)(2√2 + 8√(αn) + 8ξ(n))) 2^{−n(3α + α²/2 + H(2α)/2)}`
(E54). (The seed state of Theorem 6 is the Construction 3 state `c3Seed`; `r = ⌊αn⌋`.) -/
theorem solution (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ e : Bits n, 2 * Nat.floor (α * n) < weight e →
      weight e ≤ n - 2 * Nat.floor (α * n) →
        ‖ip (c3Seed n α ξ) (zStr e *ᵥ c3Seed n α ξ)‖ ≤
          (ξ n + (1 - α) / α * Real.sqrt (n + 1) *
            (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n) + 8 * ξ n)) *
          (2 : ℝ) ^ (-((n : ℝ) * (3 * α + α ^ 2 / 2 + H2 (2 * α) / 2))) :=
  W42T.main34 α hα0 hα1 ξ hξ
