-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.att_half_list_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:46:19.552337+00:00
-- url     : https://prove2.me/submissions/61faeef9-b19a-4816-bec8-f6da519efd5f

import Mathlib
import Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface

namespace SubsetSumPartialMatch.SubsetSum
namespace HalfCost
open Finset

lemma binEntropy_eq_real (s : ℝ) : binEntropy s = Real.binEntropy s / Real.log 2 := by
  unfold binEntropy hgen xlog2 Real.binEntropy
  simp only [Real.logb, Real.log_one, Real.log_inv]
  ring

lemma binEntropy_nonneg' {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ binEntropy s := by
  rw [binEntropy_eq_real]
  exact div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_nonneg (by norm_num))

lemma binEntropy_le_one' (s : ℝ) : binEntropy s ≤ 1 := by
  rw [binEntropy_eq_real, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

/-- `C(m, w) ≤ 2^{m h(w/m)}`. -/
lemma choose_le_two_pow_entropy (m w : ℕ) (hw : w ≤ m) (hm : 0 < m) :
    (m.choose w : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * binEntropy ((w : ℝ) / m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simp [binEntropy_eq_real]
  rcases eq_or_lt_of_le hw with rfl | hwm
  · simp [div_self hmR.ne', binEntropy_eq_real]
  set p : ℝ := (w : ℝ) / m with hp
  have hp0 : 0 < p := by rw [hp]; exact div_pos (by exact_mod_cast hw0) hmR
  have hp1 : p < 1 := by rw [hp, div_lt_one hmR]; exact_mod_cast hwm
  have hq0 : 0 < 1 - p := by linarith
  -- binomial theorem
  have hsum : ∑ k ∈ range (m + 1), p ^ k * (1 - p) ^ (m - k) * (m.choose k : ℝ) = 1 := by
    rw [← add_pow]; simp
  have hterm : p ^ w * (1 - p) ^ (m - w) * (m.choose w : ℝ) ≤ 1 := by
    have := single_le_sum (s := range (m + 1))
      (f := fun k => p ^ k * (1 - p) ^ (m - k) * (m.choose k : ℝ))
      (fun k _ => by positivity) (mem_range.2 (by omega : w < m + 1))
    linarith
  have hprod : p ^ w * (1 - p) ^ (m - w) =
      Real.exp (-((m : ℝ) * Real.binEntropy p)) := by
    have hwR : (w : ℝ) = m * p := by rw [hp]; field_simp
    have hmw : ((m - w : ℕ) : ℝ) = m * (1 - p) := by
      rw [Nat.cast_sub hw, hwR]; ring
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, hwR, hmw,
      Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hq0, ← Real.exp_add]
    congr 1
    unfold Real.binEntropy
    rw [Real.log_inv, Real.log_inv]; ring
  rw [hprod] at hterm
  have hexp := Real.exp_pos (-((m : ℝ) * Real.binEntropy p))
  have : (m.choose w : ℝ) ≤ Real.exp ((m : ℝ) * Real.binEntropy p) := by
    rw [mul_comm] at hterm
    have := (le_div_iff₀ hexp).2 (by linarith : (m.choose w : ℝ) * Real.exp (-((m : ℝ) * Real.binEntropy p)) ≤ 1)
    rwa [Real.exp_neg, one_div, inv_inv] at this
  calc (m.choose w : ℝ) ≤ Real.exp ((m : ℝ) * Real.binEntropy p) := this
    _ = (2 : ℝ) ^ ((m : ℝ) * binEntropy p) := by
      rw [Real.rpow_def_of_pos (by norm_num), binEntropy_eq_real]
      congr 1
      field_simp

lemma prod_two_one {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ∏ i, (if p i then (2 : ℕ) else 1) = 2 ^ (univ.filter p).card := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]

lemma leftList_card_le (n ℓ : ℕ) : (leftList n ℓ).card ≤ 2 ^ (n / 3 + ℓ) := by
  unfold leftList
  rw [Fintype.card_piFinset]
  have : ∀ i : Fin n, ((if i.val < n / 3 + ℓ then ({0, 1} : Finset ℤ) else {0}).card) =
      if i.val < n / 3 + ℓ then 2 else 1 := fun i => by split_ifs <;> simp
  rw [Fintype.prod_congr _ _ this, prod_two_one]
  apply Nat.pow_le_pow_right (by norm_num)
  have := Fin.card_filter_val_lt (n := n) (m := n / 3 + ℓ)
  rw [this]; omega


/-- Decoding a right vector from its prefix support and a sign/bit pattern. -/
def rdecode (n ℓ : ℕ) (S : Finset (Fin n)) (f : Fin n → Bool) : Fin n → ℤ := fun i =>
  if i.val < n / 3 then (if i ∈ S then (if f i then 1 else -1) else 0)
  else if i.val < n / 3 + ℓ then 0 else (if f i then 1 else 0)

lemma rightList_card_le (n ℓ w : ℕ) :
    (rightList n ℓ w).card ≤ (n / 3).choose w * 2 ^ w * 2 ^ (n - min n (n / 3 + ℓ)) := by
  classical
  set Pre := univ.filter fun i : Fin n => i.val < n / 3 with hPre
  set Out := univ.filter fun i : Fin n => ¬ i.val < n / 3 + ℓ with hOut
  let G : Finset (Fin n) → Finset (Fin n → Bool) := fun S =>
    Fintype.piFinset fun i => if i ∈ S ∪ Out then ({false, true} : Finset Bool) else {false}
  have hsub : rightList n ℓ w ⊆ (powersetCard w Pre).biUnion fun S => (G S).image (rdecode n ℓ S) := by
    intro b hb
    unfold rightList at hb
    rw [mem_filter, Fintype.mem_piFinset] at hb
    obtain ⟨hbv, hbw⟩ := hb
    rw [mem_biUnion]
    refine ⟨univ.filter fun i : Fin n => i.val < n / 3 ∧ b i ≠ 0, ?_, ?_⟩
    · rw [mem_powersetCard]
      refine ⟨?_, hbw⟩
      intro i hi; simp only [mem_filter, mem_univ, true_and, hPre] at hi ⊢; exact hi.1
    · rw [mem_image]
      refine ⟨fun i => decide (b i = 1), ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ (univ.filter fun i : Fin n => i.val < n / 3 ∧ b i ≠ 0) ∪ Out
        · rw [if_pos hi]; simp; tauto
        · rw [if_neg hi]
          simp only [mem_union, mem_filter, mem_univ, true_and, hOut, not_or, not_and,
            not_not] at hi
          have := hbv i
          simp only [mem_singleton, decide_eq_false_iff_not]
          by_cases h1 : i.val < n / 3
          · rw [hi.1 h1]; norm_num
          · rw [if_neg h1, if_pos hi.2] at this
            rw [mem_singleton.1 this]; norm_num
      · funext i
        have := hbv i
        simp only [rdecode, mem_filter, mem_univ, true_and]
        by_cases h1 : i.val < n / 3
        · rw [if_pos h1] at this ⊢
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h <;> simp [h, h1]
        · rw [if_neg h1] at this ⊢
          by_cases h2 : i.val < n / 3 + ℓ
          · rw [if_pos h2] at this ⊢; rw [mem_singleton.1 this]
          · rw [if_neg h2] at this ⊢
            simp only [mem_insert, mem_singleton] at this
            rcases this with h | h <;> simp [h]
  have hG : ∀ S ∈ powersetCard w Pre, ((G S).image (rdecode n ℓ S)).card ≤ 2 ^ (w + Out.card) := by
    intro S hS
    rw [mem_powersetCard] at hS
    refine card_image_le.trans ?_
    simp only [G]
    rw [Fintype.card_piFinset]
    have : ∀ i : Fin n, ((if i ∈ S ∪ Out then ({false, true} : Finset Bool) else {false}).card) =
        if i ∈ S ∪ Out then 2 else 1 := fun i => by split_ifs <;> simp
    rw [Fintype.prod_congr _ _ this, prod_two_one]
    apply Nat.pow_le_pow_right (by norm_num)
    have : univ.filter (fun i => i ∈ S ∪ Out) = S ∪ Out := by ext; simp
    rw [this, ← hS.2]; exact card_union_le _ _
  have hOutc : Out.card = n - min n (n / 3 + ℓ) := by
    have h1 := Fin.card_filter_val_lt (n := n) (m := n / 3 + ℓ)
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i : Fin n => i.val < n / 3 + ℓ)
    simp only [card_univ, Fintype.card_fin] at h2
    rw [hOut]
    have : (univ.filter fun i : Fin n => (i : ℕ) < n / 3 + ℓ).card = min n (n / 3 + ℓ) := h1
    omega
  have hPrec : Pre.card = n / 3 := by
    have := Fin.card_filter_val_lt (n := n) (m := n / 3); rw [hPre, this]; omega
  calc (rightList n ℓ w).card ≤ _ := card_le_card hsub
    _ ≤ ∑ S ∈ powersetCard w Pre, ((G S).image (rdecode n ℓ S)).card := card_biUnion_le
    _ ≤ ∑ S ∈ powersetCard w Pre, 2 ^ (w + Out.card) := sum_le_sum hG
    _ = (n / 3).choose w * 2 ^ w * 2 ^ (n - min n (n / 3 + ℓ)) := by
      rw [sum_const, card_powersetCard, hPrec, smul_eq_mul, pow_add, hOutc, mul_assoc]


lemma two_rpow_nat (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
  rw [Real.rpow_natCast]; push_cast; rfl

lemma binEntropy_ge_two_mul {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : 2 * s ≤ binEntropy s := by
  rw [binEntropy_eq_real, le_div_iff₀ (Real.log_pos (by norm_num))]
  have hc := Real.strictConcave_binEntropy.concaveOn
  have := hc.2 (show (0:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (2⁻¹:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (0:ℝ) ≤ 1 - 2 * s by linarith) (show (0:ℝ) ≤ 2 * s by linarith)
    (show (1 - 2 * s) + 2 * s = (1:ℝ) by ring)
  simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_two_inv, mul_zero, zero_add] at this
  have e : 2 * s * 2⁻¹ = s := by ring
  rw [e] at this; linarith

lemma card_filter_lt_le (n c : ℕ) : (univ.filter fun i : Fin n => i.val < c).card ≤ c := by
  rw [Fin.card_filter_val_lt]; omega

lemma card_filter_Ico_le (n a c : ℕ) :
    (univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < c).card ≤ c - a := by
  have := Finset.card_le_card_of_injOn (s := univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < c)
    (fun i : Fin n => i.val) (t := Finset.Ico a c)
    (fun i hi => by have := (Finset.mem_filter.1 hi).2; simp [this.1, this.2])
    (Fin.val_injective.injOn)
  simpa using this

lemma card_filter_ge_le (n c : ℕ) :
    (univ.filter fun i : Fin n => c ≤ i.val).card ≤ n - c := by
  have := Finset.card_le_card_of_injOn (s := univ.filter fun i : Fin n => c ≤ i.val)
    (fun i : Fin n => i.val) (t := Finset.Ico c n)
    (fun i hi => by have := (Finset.mem_filter.1 hi).2; simp [this, i.isLt])
    (Fin.val_injective.injOn)
  simpa using this

lemma bin_card {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Fintype.piFinset fun i => if p i then ({0, 1} : Finset ℤ) else {0}).card =
      2 ^ (univ.filter p).card := by
  rw [Fintype.card_piFinset]
  have : ∀ i : Fin n, ((if p i then ({0, 1} : Finset ℤ) else {0}).card) =
      if p i then 2 else 1 := fun i => by split_ifs <;> simp
  rw [Fintype.prod_congr _ _ this, prod_two_one]

def tdecode {n : ℕ} (T Bi : Fin n → Prop) [DecidablePred T] [DecidablePred Bi]
    (S : Finset (Fin n)) (f : Fin n → Bool) : Fin n → ℤ := fun i =>
  if T i then (if i ∈ S then (if f i then 1 else -1) else 0)
  else if Bi i then (if f i then 1 else 0) else 0

lemma tern_card_le {n : ℕ} (T Bi : Fin n → Prop) [DecidablePred T] [DecidablePred Bi]
    (w : ℕ) (Q : (Fin n → ℤ) → Prop) [DecidablePred Q]
    (hQ : ∀ b, Q b → (univ.filter fun i => T i ∧ b i ≠ 0).card ≤ w) :
    ((Fintype.piFinset fun i : Fin n =>
        if T i then ({-1, 0, 1} : Finset ℤ) else if Bi i then {0, 1} else {0}).filter Q).card ≤
      2 ^ (univ.filter T).card * 2 ^ w * 2 ^ (univ.filter Bi).card := by
  classical
  set TS := univ.filter T with hTS
  set BS := univ.filter Bi with hBS
  let G : Finset (Fin n) → Finset (Fin n → Bool) := fun S =>
    Fintype.piFinset fun i => if i ∈ S ∪ BS then ({false, true} : Finset Bool) else {false}
  have hsub : ((Fintype.piFinset fun i : Fin n =>
        if T i then ({-1, 0, 1} : Finset ℤ) else if Bi i then {0, 1} else {0}).filter Q) ⊆
      (TS.powerset.filter fun S => S.card ≤ w).biUnion
        fun S => (G S).image (tdecode T Bi S) := by
    intro b hb
    rw [mem_filter, Fintype.mem_piFinset] at hb
    obtain ⟨hbv, hbQ⟩ := hb
    rw [mem_biUnion]
    refine ⟨univ.filter fun i => T i ∧ b i ≠ 0, ?_, ?_⟩
    · rw [mem_filter, mem_powerset]
      refine ⟨fun i hi => ?_, hQ b hbQ⟩
      simp only [mem_filter, mem_univ, true_and, hTS] at hi ⊢; exact hi.1
    · rw [mem_image]
      refine ⟨fun i => decide (b i = 1), ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ (univ.filter fun i => T i ∧ b i ≠ 0) ∪ BS
        · rw [if_pos hi]; simp; tauto
        · rw [if_neg hi]
          simp only [mem_union, mem_filter, mem_univ, true_and, hBS, not_or, not_and,
            not_not] at hi
          have := hbv i
          simp only [mem_singleton, decide_eq_false_iff_not]
          by_cases h1 : T i
          · rw [hi.1 h1]; norm_num
          · rw [if_neg h1, if_neg hi.2] at this
            rw [mem_singleton.1 this]; norm_num
      · funext i
        have := hbv i
        simp only [tdecode, mem_filter, mem_univ, true_and]
        by_cases h1 : T i
        · rw [if_pos h1] at this ⊢
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h <;> simp [h, h1]
        · rw [if_neg h1] at this ⊢
          by_cases h2 : Bi i
          · rw [if_pos h2] at this ⊢
            simp only [mem_insert, mem_singleton] at this
            rcases this with h | h <;> simp [h]
          · rw [if_neg h2] at this ⊢; rw [mem_singleton.1 this]
  have hG : ∀ S ∈ TS.powerset.filter (fun S => S.card ≤ w),
      ((G S).image (tdecode T Bi S)).card ≤ 2 ^ (w + BS.card) := by
    intro S hS
    rw [mem_filter] at hS
    refine card_image_le.trans ?_
    simp only [G]
    rw [Fintype.card_piFinset]
    have : ∀ i : Fin n, ((if i ∈ S ∪ BS then ({false, true} : Finset Bool) else {false}).card) =
        if i ∈ S ∪ BS then 2 else 1 := fun i => by split_ifs <;> simp
    rw [Fintype.prod_congr _ _ this, prod_two_one]
    apply Nat.pow_le_pow_right (by norm_num)
    have : univ.filter (fun i => i ∈ S ∪ BS) = S ∪ BS := by ext; simp
    rw [this]; exact (card_union_le _ _).trans (by omega)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ S ∈ TS.powerset.filter (fun S => S.card ≤ w), ((G S).image (tdecode T Bi S)).card :=
        card_biUnion_le
    _ ≤ ∑ S ∈ TS.powerset.filter (fun S => S.card ≤ w), 2 ^ (w + BS.card) := sum_le_sum hG
    _ ≤ 2 ^ TS.card * 2 ^ (w + BS.card) := by
        rw [sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        exact (card_filter_le _ _).trans (by rw [card_powerset])
    _ = _ := by rw [pow_add, mul_assoc]


lemma leftHalf1_card (n ℓ : ℕ) : (leftHalf1 n ℓ).card ≤ 2 ^ leftMid n ℓ := by
  unfold leftHalf1
  rw [bin_card]
  exact Nat.pow_le_pow_right (by norm_num) (card_filter_lt_le n _)

lemma leftHalf2_card (n ℓ : ℕ) : (leftHalf2 n ℓ).card ≤ 2 ^ (n / 3 + ℓ - leftMid n ℓ) := by
  unfold leftHalf2
  rw [bin_card]
  exact Nat.pow_le_pow_right (by norm_num) (card_filter_Ico_le n _ _)

lemma rightHalf1_card (n ℓ w : ℕ) :
    (rightHalf1 n ℓ w).card ≤ 2 ^ (n / 6) * 2 ^ w * 2 ^ (rightMid n ℓ - (n / 3 + ℓ)) := by
  unfold rightHalf1
  refine (tern_card_le (fun i : Fin n => i.val < n / 6)
    (fun i : Fin n => n / 3 + ℓ ≤ i.val ∧ i.val < rightMid n ℓ) w
    (fun b => prefixNnz b ≤ w) ?_).trans ?_
  · intro b hb
    refine le_trans (card_le_card ?_) hb
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · gcongr
    · norm_num
    · exact card_filter_lt_le n _
    · norm_num
    · exact card_filter_Ico_le n _ _

lemma rightHalf2_card (n ℓ w : ℕ) :
    (rightHalf2 n ℓ w).card ≤ 2 ^ (n / 3 - n / 6) * 2 ^ w * 2 ^ (n - rightMid n ℓ) := by
  unfold rightHalf2
  refine (tern_card_le (fun i : Fin n => n / 6 ≤ i.val ∧ i.val < n / 3)
    (fun i : Fin n => rightMid n ℓ ≤ i.val) w
    (fun b => prefixNnz b ≤ w) ?_).trans ?_
  · intro b hb
    refine le_trans (card_le_card ?_) hb
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨hi.1.2, hi.2⟩
  · gcongr
    · norm_num
    · exact card_filter_Ico_le n _ _
    · norm_num
    · exact card_filter_ge_le n _

lemma nat_le_two_rpow {N e : ℕ} {B : ℝ} (h : N ≤ 2 ^ e) (he : (e : ℝ) ≤ B) :
    (N : ℝ) ≤ (2 : ℝ) ^ B := by
  have h2 : (N : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast h
  rw [two_rpow_nat] at h2
  exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)

theorem half_sizes {l r ξ : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) {n : ℕ} (hn : 6 ∣ n) (hpos : 0 < n) (w : ℕ) (hw : w ≤ n / 6) :
    ((leftHalf1 n (splitPoint n l r (density n w))).card : ℝ) ≤
        (2 : ℝ) ^ (5 * (n : ℝ) / 12 + 1) ∧
      ((leftHalf2 n (splitPoint n l r (density n w))).card : ℝ) ≤
        (2 : ℝ) ^ (5 * (n : ℝ) / 12 + 1) ∧
      ((rightHalf1 n (splitPoint n l r (density n w)) w).card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 2 - ξ / 6) * n + 2) ∧
      ((rightHalf2 n (splitPoint n l r (density n w)) w).card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 2 - ξ / 6) * n + 2) := by
  obtain ⟨k, rfl⟩ := hn
  have hm3 : 6 * k / 3 = 2 * k := by omega
  have hk6 : 6 * k / 6 = k := by omega
  have hkpos : 0 < k := by omega
  rw [hk6] at hw
  set m : ℕ := 2 * k with hmdef
  have hmR : ((6 * k : ℕ) : ℝ) = 3 * (m : ℝ) := by rw [hmdef]; push_cast; ring
  have hmpos : (0 : ℝ) < m := by rw [hmdef]; positivity
  set s := density (6 * k) w with hsdef
  have hs : s = (w : ℝ) / m := by
    rw [hsdef, density, hmR]; field_simp
  have hwR : (w : ℝ) ≤ m / 2 := by
    have : (w : ℝ) ≤ k := by exact_mod_cast hw
    rw [hmdef]; push_cast; linarith
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 / 2 := by
    rw [hs, div_le_iff₀ hmpos]; linarith
  have hwsm : (w : ℝ) = s * m := by rw [hs]; field_simp
  set h := binEntropy s with hhdef
  have hh0 : 0 ≤ h := binEntropy_nonneg' hs0 (by linarith)
  have hh1 : h ≤ 1 := binEntropy_le_one' s
  have hh2 : 2 * s ≤ h := binEntropy_ge_two_mul hs0 hs1
  set E := 1 + h + s - 2 * (l - r) * (1 - s) with hE
  have hlr' : l - r ≤ 1 / 2 - 2 * ξ := by linarith
  have hrl' : r - l ≤ 1 / 2 := by linarith
  have hE3 : E ≤ 3 := by
    rw [hE]; nlinarith [mul_le_mul_of_nonneg_right hrl' (by linarith : (0:ℝ) ≤ 1 - s)]
  have hE4 : 4 * s + 2 * ξ ≤ E := by
    rw [hE]
    nlinarith [mul_le_mul_of_nonneg_right hlr' (by linarith : (0:ℝ) ≤ 1 - s),
      mul_nonneg hξ.le (by linarith : (0:ℝ) ≤ 1 / 2 - s)]
  have hE0 : 0 ≤ E := by nlinarith
  set ℓ := splitPoint (6 * k) l r s with hℓdef
  have hn6 : ((6 * k : ℕ) : ℝ) / 6 = (m : ℝ) / 2 := by rw [hmR]; ring
  have hℓeq : ℓ = 2 * ⌊(m : ℝ) / 2 * E / 2⌋₊ := by
    rw [hℓdef, splitPoint, hn6]
  have hX0 : 0 ≤ (m : ℝ) / 2 * E / 2 := by positivity
  have hℓle : (ℓ : ℝ) ≤ (m : ℝ) / 2 * E := by
    rw [hℓeq]; push_cast
    have := Nat.floor_le hX0; linarith
  have hℓge : (m : ℝ) / 2 * E - 2 < ℓ := by
    rw [hℓeq]; push_cast
    have := Nat.lt_floor_add_one ((m : ℝ) / 2 * E / 2); linarith
  have hkR : (m : ℝ) = 2 * k := by rw [hmdef]; push_cast; ring
  have hℓ3 : ℓ ≤ 3 * k := by
    have : (ℓ : ℝ) ≤ 3 * k := by
      have := mul_le_mul_of_nonneg_left hE3 (by positivity : (0:ℝ) ≤ (m : ℝ) / 2)
      rw [hkR] at this hℓle; linarith
    exact_mod_cast this
  have hkE : (k : ℝ) * (4 * s + 2 * ξ) ≤ k * E :=
    mul_le_mul_of_nonneg_left hE4 (by positivity)
  have hnR : ((6 * k : ℕ) : ℝ) = 6 * k := by push_cast; ring
  rw [hnR]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine nat_le_two_rpow (leftHalf1_card _ _) ?_
    have : 2 * leftMid (6 * k) ℓ ≤ 5 * k := by unfold leftMid; omega
    have : (2 * leftMid (6 * k) ℓ : ℕ) ≤ ((5 * k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  · refine nat_le_two_rpow (leftHalf2_card _ _) ?_
    have : 2 * (6 * k / 3 + ℓ - leftMid (6 * k) ℓ) ≤ 5 * k + 1 := by unfold leftMid; omega
    have : ((2 * (6 * k / 3 + ℓ - leftMid (6 * k) ℓ) : ℕ) : ℝ) ≤ ((5 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at this; linarith
  · refine nat_le_two_rpow ((rightHalf1_card _ _ _).trans_eq (by rw [← pow_add, ← pow_add])) ?_
    have h1 : 2 * (rightMid (6 * k) ℓ - (6 * k / 3 + ℓ)) + ℓ ≤ 4 * k := by
      unfold rightMid; omega
    have h1' : ((2 * (rightMid (6 * k) ℓ - (6 * k / 3 + ℓ)) + ℓ : ℕ) : ℝ) ≤ ((4 * k : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [hk6]; push_cast at h1' ⊢
    rw [hkR] at hℓge hwsm
    nlinarith
  · refine nat_le_two_rpow ((rightHalf2_card _ _ _).trans_eq (by rw [← pow_add, ← pow_add])) ?_
    have h1 : 2 * (6 * k - rightMid (6 * k) ℓ) + ℓ ≤ 4 * k + 1 := by
      unfold rightMid; omega
    have h1' : ((2 * (6 * k - rightMid (6 * k) ℓ) + ℓ : ℕ) : ℝ) ≤ ((4 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : 6 * k / 3 - 6 * k / 6 = k := by omega
    rw [h3]; push_cast at h1' ⊢
    rw [hkR] at hℓge hwsm
    nlinarith
end HalfCost
end SubsetSumPartialMatch.SubsetSum

open SubsetSumPartialMatch.SubsetSum in
theorem solution {l r ξ : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) {n : ℕ} (hn : 6 ∣ n) (hpos : 0 < n) (w : ℕ) (hw : w ≤ n / 6) :
    ((leftHalf1 n (splitPoint n l r (density n w))).card : ℝ) ≤
        (2 : ℝ) ^ (5 * (n : ℝ) / 12 + 1) ∧
      ((leftHalf2 n (splitPoint n l r (density n w))).card : ℝ) ≤
        (2 : ℝ) ^ (5 * (n : ℝ) / 12 + 1) ∧
      ((rightHalf1 n (splitPoint n l r (density n w)) w).card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 2 - ξ / 6) * n + 2) ∧
      ((rightHalf2 n (splitPoint n l r (density n w)) w).card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 2 - ξ / 6) * n + 2) :=
  SubsetSumPartialMatch.SubsetSum.HalfCost.half_sizes hl hr hξ hlr hn hpos w hw
