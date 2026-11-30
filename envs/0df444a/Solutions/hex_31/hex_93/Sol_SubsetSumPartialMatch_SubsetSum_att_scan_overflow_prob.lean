-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.att_scan_overflow_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:35.670978+00:00
-- url     : https://prove2.me/submissions/65119b6a-737b-46c2-a767-1c861a8a7895

import Mathlib
import Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface

namespace SubsetSumPartialMatch.SubsetSum
open Finset

namespace ScanProb

open Classical in
/-- For fixed `x₁` and `c`, at most `2q` values `β < p` make the pair scanned. -/
lemma count_beta (P q p : ℕ) (hp : p = P * q) (hq : 0 < q) (hP : 0 < P) (x1 c : ℤ) :
    ((range p).filter (fun β : ℕ => Scanned p q x1 ((c + (β : ℤ)) % (p : ℤ)))).card ≤ 2 * q := by
  classical
  have hpq : p / q = P := by rw [hp]; exact Nat.mul_div_cancel P hq
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hPZ : (0 : ℤ) < P := by exact_mod_cast hP
  have hp0 : (0 : ℤ) < p := by rw [hp]; push_cast; positivity
  set a : ℤ := x1 / q
  set t1 : ℤ := (-a) % P
  set t2 : ℤ := ((P : ℤ) - 1 - a) % P
  let T : Finset ℤ := Ico (t1 * q) (t1 * q + q) ∪ Ico (t2 * q) (t2 * q + q)
  have hT : T.card ≤ 2 * q := by
    refine (card_union_le _ _).trans ?_
    simp only [Int.card_Ico]
    have : t1 * q + q - t1 * q = q := by ring
    have h2 : t2 * q + q - t2 * q = q := by ring
    rw [this, h2]; simp; omega
  refine le_trans (card_le_card_of_injOn (fun β : ℕ => (c + (β : ℤ)) % (p : ℤ)) ?_ ?_) hT
  · intro β hβ
    simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hβ
    obtain ⟨_, hs⟩ := hβ
    set x := (c + (β : ℤ)) % (p : ℤ) with hx
    have hx0 : 0 ≤ x := Int.emod_nonneg _ hp0.ne'
    have hxp : x < p := Int.emod_lt_of_pos _ hp0
    set u := x / q with hu
    have hu0 : 0 ≤ u := Int.ediv_nonneg hx0 hqZ.le
    have huP : u < P := by
      rw [hu, Int.ediv_lt_iff_lt_mul hqZ]; rw [hp] at hxp; push_cast at hxp; linarith
    have hlo : u * q ≤ x := Int.ediv_mul_le x hqZ.ne'
    have hhi : x < u * q + q := by
      have := Int.lt_ediv_add_one_mul_self x hqZ; linarith
    unfold Scanned at hs
    rw [hpq] at hs
    have huu : u % P = u := Int.emod_eq_of_lt hu0 huP
    simp only [coe_union, Set.mem_union, coe_Ico, Set.mem_Ico, T]
    rcases hs with hs | hs
    · left
      have h1 : (u - (-a)) % P = 0 := by
        have : u - (-a) = a + u := by ring
        rw [this]; exact hs
      have h2 : u % P = (-a) % P := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr h1
      have : u = t1 := by rw [← huu, h2]
      rw [← this]; exact ⟨hlo, hhi⟩
    · right
      have hP1 : ((P : ℤ) - 1) % P = (P : ℤ) - 1 := Int.emod_eq_of_lt (by linarith) (by linarith)
      have h0 : ((a + u) - ((P : ℤ) - 1)) % P = 0 :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp (by rw [hs, hP1])
      have h1 : (u - ((P : ℤ) - 1 - a)) % P = 0 := by
        have : u - ((P : ℤ) - 1 - a) = (a + u) - ((P : ℤ) - 1) := by ring
        rw [this]; exact h0
      have h2 : u % P = ((P : ℤ) - 1 - a) % P := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr h1
      have : u = t2 := by rw [← huu, h2]
      rw [← this]; exact ⟨hlo, hhi⟩
  · intro β hβ β' hβ' h
    simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hβ hβ'
    simp only at h
    have h1 : ((c + (β : ℤ)) - (c + (β' : ℤ))) % p = 0 :=
      (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp h
    have h2 : ((β : ℤ) - β') % p = 0 := by
      have : (c + (β : ℤ)) - (c + (β' : ℤ)) = (β : ℤ) - β' := by ring
      rw [← this]; exact h1
    have hd : (p : ℤ) ∣ (β : ℤ) - β' := Int.dvd_of_emod_eq_zero h2
    have hb1 : (β : ℤ) < p := by exact_mod_cast hβ.1
    have hb2 : (β' : ℤ) < p := by exact_mod_cast hβ'.1
    have habs : |(β : ℤ) - β'| < p := by rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hd habs
    omega

open Classical in
/-- Markov-type counting: if every element is hit by at most `2q` values of `β` for each `α`,
then few hash pairs `(α,β)` hit more than `cap` elements. -/
lemma markov_count {X : Type} (p q cap : ℕ) (Xs : Finset X) (S : ℕ → ℕ → X → Prop)
    (h : ∀ α < p, ∀ x ∈ Xs, ((range p).filter (fun β => S α β x)).card ≤ 2 * q) :
    ((range p ×ˢ range p).filter
        (fun ab => cap < (Xs.filter (fun x => S ab.1 ab.2 x)).card)).card * (cap + 1) ≤
      Xs.card * (p * (2 * q)) := by
  set F : ℕ × ℕ → ℕ := fun ab => (Xs.filter (fun x => S ab.1 ab.2 x)).card
  set bad := (range p ×ˢ range p).filter (fun ab => cap < F ab)
  have h1 : bad.card * (cap + 1) ≤ ∑ ab ∈ bad, F ab := by
    have := card_nsmul_le_sum bad F (cap + 1) (fun ab hab => (mem_filter.mp hab).2)
    simpa [smul_eq_mul] using this
  have h2 : ∑ ab ∈ bad, F ab ≤ ∑ ab ∈ range p ×ˢ range p, F ab :=
    sum_le_sum_of_subset (filter_subset _ _)
  have h3 : ∑ ab ∈ range p ×ˢ range p, F ab =
      ∑ x ∈ Xs, ∑ ab ∈ range p ×ˢ range p, (if S ab.1 ab.2 x then 1 else 0) := by
    simp only [F, card_filter]
    exact sum_comm
  have h4 : ∀ x ∈ Xs, ∑ ab ∈ range p ×ˢ range p, (if S ab.1 ab.2 x then 1 else 0) ≤ p * (2 * q) := by
    intro x hx
    rw [sum_product]
    calc ∑ α ∈ range p, ∑ β ∈ range p, (if S α β x then 1 else 0)
        = ∑ α ∈ range p, ((range p).filter (fun β => S α β x)).card := by
          refine sum_congr rfl fun α _ => ?_; rw [card_filter]
      _ ≤ ∑ α ∈ range p, 2 * q := sum_le_sum fun α hα => h α (mem_range.mp hα) x hx
      _ = p * (2 * q) := by simp
  calc bad.card * (cap + 1) ≤ ∑ ab ∈ range p ×ˢ range p, F ab := h1.trans h2
    _ ≤ ∑ x ∈ Xs, p * (2 * q) := by rw [h3]; exact sum_le_sum h4
    _ = Xs.card * (p * (2 * q)) := by simp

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

lemma lh1_mem {n ℓ : ℕ} {b : Fin n → ℤ} (hb : b ∈ leftHalf1 n ℓ) (i : Fin n) :
    (i.val < leftMid n ℓ ∧ (b i = 0 ∨ b i = 1)) ∨ b i = 0 := by
  unfold leftHalf1 at hb; rw [Fintype.mem_piFinset] at hb
  have := hb i; split_ifs at this with h <;> simp at this <;> tauto

lemma lh2_mem {n ℓ : ℕ} {b : Fin n → ℤ} (hb : b ∈ leftHalf2 n ℓ) (i : Fin n) :
    (leftMid n ℓ ≤ i.val ∧ i.val < n / 3 + ℓ ∧ (b i = 0 ∨ b i = 1)) ∨ b i = 0 := by
  unfold leftHalf2 at hb; rw [Fintype.mem_piFinset] at hb
  have := hb i; split_ifs at this with h <;> simp at this <;> tauto

lemma rh1_mem {n ℓ w : ℕ} {b : Fin n → ℤ} (hb : b ∈ rightHalf1 n ℓ w) (i : Fin n) :
    (i.val < n / 6 ∧ (b i = -1 ∨ b i = 0 ∨ b i = 1)) ∨
      (n / 3 + ℓ ≤ i.val ∧ i.val < rightMid n ℓ ∧ (b i = 0 ∨ b i = 1)) ∨ b i = 0 := by
  unfold rightHalf1 at hb; rw [mem_filter, Fintype.mem_piFinset] at hb
  have := hb.1 i; split_ifs at this with h1 h2 <;> simp at this <;> tauto

lemma rh2_mem {n ℓ w : ℕ} {b : Fin n → ℤ} (hb : b ∈ rightHalf2 n ℓ w) (i : Fin n) :
    (n / 6 ≤ i.val ∧ i.val < n / 3 ∧ (b i = -1 ∨ b i = 0 ∨ b i = 1)) ∨
      (rightMid n ℓ ≤ i.val ∧ (b i = 0 ∨ b i = 1)) ∨ b i = 0 := by
  unfold rightHalf2 at hb; rw [mem_filter, Fintype.mem_piFinset] at hb
  have := hb.1 i; split_ifs at this with h1 h2 <;> simp at this <;> tauto

lemma leftPairs_card_le (n ℓ : ℕ) :
    (leftHalf1 n ℓ ×ˢ leftHalf2 n ℓ).card ≤ 2 ^ (n / 3 + ℓ) := by
  refine le_trans ?_ (leftList_card_le n ℓ)
  refine card_le_card_of_injOn (fun ab => ab.1 + ab.2) ?_ ?_
  · intro ab hab
    simp only [coe_product, Set.mem_prod, mem_coe] at hab
    simp only [mem_coe]
    unfold leftList; rw [Fintype.mem_piFinset]; intro i
    have h1 := lh1_mem hab.1 i; have h2 := lh2_mem hab.2 i
    simp only [Pi.add_apply]
    unfold leftMid at h1 h2
    split_ifs with h <;> simp <;> omega
  · intro ab hab ab' hab' h
    simp only [coe_product, Set.mem_prod, mem_coe] at hab hab'
    have e := fun i => congrFun h i
    simp only [Pi.add_apply] at e
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    · have h1 := lh1_mem hab.1 i; have h2 := lh2_mem hab.2 i
      have h1' := lh1_mem hab'.1 i; have h2' := lh2_mem hab'.2 i
      have := e i
      omega

lemma prefixNnz_add {n ℓ w : ℕ} {b1 b2 : Fin n → ℤ} (h1 : b1 ∈ rightHalf1 n ℓ w)
    (h2 : b2 ∈ rightHalf2 n ℓ w) : prefixNnz (b1 + b2) = prefixNnz b1 + prefixNnz b2 := by
  classical
  unfold prefixNnz
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have a1 := rh1_mem h1 i; have a2 := rh2_mem h2 i
  simp only [Pi.add_apply]
  unfold rightMid at a1 a2
  split_ifs <;> omega

lemma rightPairs_card_le (n ℓ w : ℕ) :
    ((rightHalf1 n ℓ w ×ˢ rightHalf2 n ℓ w).filter
        (fun bb => prefixNnz bb.1 + prefixNnz bb.2 = w)).card ≤
      (n / 3).choose w * 2 ^ w * 2 ^ (n - min n (n / 3 + ℓ)) := by
  refine le_trans ?_ (rightList_card_le n ℓ w)
  refine card_le_card_of_injOn (fun bb => bb.1 + bb.2) ?_ ?_
  · intro bb hbb
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hbb
    obtain ⟨⟨hb1, hb2⟩, hw⟩ := hbb
    simp only [mem_coe]
    unfold rightList; rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := rh1_mem hb1 i; have h2 := rh2_mem hb2 i
      simp only [Pi.add_apply]
      unfold rightMid at h1 h2
      split_ifs with h h' <;> simp <;> omega
    · have := prefixNnz_add hb1 hb2
      unfold prefixNnz at this; rw [this]; exact hw
  · intro bb hbb bb' hbb' h
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hbb hbb'
    have e := fun i => congrFun h i
    simp only [Pi.add_apply] at e
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    · have h1 := rh1_mem hbb.1.1 i; have h2 := rh2_mem hbb.1.2 i
      have h1' := rh1_mem hbb'.1.1 i; have h2' := rh2_mem hbb'.1.2 i
      have := e i
      unfold rightMid at h1 h2 h1' h2'
      omega

theorem nsum_pos {n : ℕ} (z : Fin n → ℤ) : 0 < Nsum z := by
  unfold Nsum prefixSums
  apply card_pos.mpr
  exact ⟨0, mem_image.mpr ⟨∅, empty_mem_powerset _, by simp⟩⟩

end ScanProb

end SubsetSumPartialMatch.SubsetSum

open Finset SubsetSumPartialMatch.SubsetSum SubsetSumPartialMatch.SubsetSum.ScanProb

set_option maxHeartbeats 2000000 in
theorem solution {n : ℕ} (hn : 6 ∣ n) (hpos : 0 < n) (z : Fin n → ℤ) (τ : ℤ)
    (w ℓ : ℕ) (hw : w ≤ n / 6) :
    hashProb (hashModulus z τ) (fun α β =>
        capLeft n ℓ (Nsum z) < scanLeft z ℓ (hashModulus z τ) (hashWindow z τ) α β ∨
        capRight n ℓ w (Nsum z) < scanRight z τ ℓ w (hashModulus z τ) (hashWindow z τ) α β) ≤
      1 / (4 * (n : ℝ) ^ 2) := by
  classical
  set N := Nsum z with hNdef
  have hN : 0 < N := nsum_pos z
  set p := hashModulus z τ with hpdef
  set q := hashWindow z τ with hqdef
  set L := Nat.log 2 N with hLdef
  set S : ℕ := τ.natAbs + ∑ i, (z i).natAbs + 1 with hSdef
  set U := Nat.log 2 (2 * N * S) + 1 with hUdef
  have hLU : L ≤ U := by
    have : L ≤ Nat.log 2 (2 * N * S) := Nat.log_mono_right (by
      have : 1 ≤ S := by omega
      nlinarith)
    omega
  have hp2 : p = 2 ^ U := rfl
  have hdvd : 2 ^ L ∣ p := by rw [hp2]; exact pow_dvd_pow 2 hLU
  have hp : p = 2 ^ L * q := (Nat.mul_div_cancel' hdvd).symm
  have hppos : 0 < p := by rw [hp2]; positivity
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hp; omega
    · exact h
  have hP0 : 0 < 2 ^ L := by positivity
  clear_value p q S U
  clear hp2 hdvd hLU
  -- left
  set capL := capLeft n ℓ N with hcapL
  set capR := capRight n ℓ w N with hcapR
  set XL := leftHalf1 n ℓ ×ˢ leftHalf2 n ℓ with hXL
  set XR := (rightHalf1 n ℓ w ×ˢ rightHalf2 n ℓ w).filter
    (fun bb => prefixNnz bb.1 + prefixNnz bb.2 = w) with hXR
  set badL := (range p ×ˢ range p).filter (fun ab => capL < scanLeft z ℓ p q ab.1 ab.2)
  set badR := (range p ×ˢ range p).filter (fun ab => capR < scanRight z τ ℓ w p q ab.1 ab.2)
  have hmL : badL.card * (capL + 1) ≤ XL.card * (p * (2 * q)) := by
    have := markov_count p q capL XL
      (fun α β (x : (Fin n → ℤ) × (Fin n → ℤ)) =>
        Scanned p q (((α : ℤ) * dot x.1 z) % (p : ℤ)) (((α : ℤ) * dot x.2 z + β) % (p : ℤ)))
      (fun α _ x _ => count_beta (2 ^ L) q p hp hq0 hP0 _ _)
    exact this
  have hmR : badR.card * (capR + 1) ≤ XR.card * (p * (2 * q)) := by
    have := markov_count p q capR XR
      (fun α β (x : (Fin n → ℤ) × (Fin n → ℤ)) =>
        Scanned p q ((-((α : ℤ) * dot x.1 z)) % (p : ℤ))
          (((α : ℤ) * (τ - dot x.2 z) + β) % (p : ℤ)))
      (fun α _ x _ => count_beta (2 ^ L) q p hp hq0 hP0 _ _)
    have e : ∀ ab : ℕ × ℕ, scanRight z τ ℓ w p q ab.1 ab.2 =
        (XR.filter (fun x => Scanned p q ((-((ab.1 : ℤ) * dot x.1 z)) % (p : ℤ))
          (((ab.1 : ℤ) * (τ - dot x.2 z) + ab.2) % (p : ℤ)))).card := by
      intro ab; unfold scanRight; rw [hXR, filter_filter]
    simp only [badR, e]; exact this
  have hXLc : XL.card ≤ 2 ^ (n / 3 + ℓ) := leftPairs_card_le n ℓ
  have hXRc : XR.card ≤ (n / 3).choose w * 2 ^ w * 2 ^ (n - n / 3 - ℓ) := by
    have := rightPairs_card_le n ℓ w
    have e : n - min n (n / 3 + ℓ) = n - n / 3 - ℓ := by omega
    rwa [e] at this
  have hcL : 16 * n ^ 2 * XL.card ≤ (capL + 1) * 2 ^ L := by
    have h1 := Nat.lt_div_mul_add (a := 16 * n ^ 2 * 2 ^ (n / 3 + ℓ)) hP0
    have h2 : 16 * n ^ 2 * XL.card ≤ 16 * n ^ 2 * 2 ^ (n / 3 + ℓ) := Nat.mul_le_mul_left _ hXLc
    show _ ≤ (16 * n ^ 2 * 2 ^ (n / 3 + ℓ) / 2 ^ L + 1) * 2 ^ L
    rw [add_mul, one_mul]; omega
  have hcR : 16 * n ^ 2 * XR.card ≤ (capR + 1) * 2 ^ L := by
    have h1 := Nat.lt_div_mul_add
      (a := 16 * n ^ 2 * ((n / 3).choose w * 2 ^ w * 2 ^ (n - n / 3 - ℓ))) hP0
    have h2 : 16 * n ^ 2 * XR.card ≤ 16 * n ^ 2 * ((n / 3).choose w * 2 ^ w * 2 ^ (n - n / 3 - ℓ)) :=
      Nat.mul_le_mul_left _ hXRc
    show _ ≤ (16 * n ^ 2 * ((n / 3).choose w * 2 ^ w * 2 ^ (n - n / 3 - ℓ)) / 2 ^ L + 1) * 2 ^ L
    rw [add_mul, one_mul]; omega
  have fin : ∀ (bad cap X : ℕ), bad * (cap + 1) ≤ X * (p * (2 * q)) →
      16 * n ^ 2 * X ≤ (cap + 1) * 2 ^ L → bad * (8 * n ^ 2) ≤ p ^ 2 := by
    intro bad cap X hm hc
    have key : (bad * (8 * n ^ 2)) * ((cap + 1) * 2 ^ L) ≤ (p ^ 2) * ((cap + 1) * 2 ^ L) := by
      calc (bad * (8 * n ^ 2)) * ((cap + 1) * 2 ^ L) = (bad * (cap + 1)) * (8 * n ^ 2 * 2 ^ L) := by ring
        _ ≤ (X * (p * (2 * q))) * (8 * n ^ 2 * 2 ^ L) := Nat.mul_le_mul_right _ hm
        _ = (16 * n ^ 2 * X) * (p * (2 ^ L * q)) := by ring
        _ ≤ ((cap + 1) * 2 ^ L) * (p * p) := by rw [← hp]; exact Nat.mul_le_mul_right _ hc
        _ = p ^ 2 * ((cap + 1) * 2 ^ L) := by ring
    exact Nat.le_of_mul_le_mul_right key (by positivity)
  have hL := fin _ _ _ hmL hcL
  have hR := fin _ _ _ hmR hcR
  have hF : ∀ s : Finset (ℕ × ℕ), s ⊆ badL ∪ badR →
      ((s.card : ℕ) : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    intro s hs
    have hc := (card_le_card hs).trans (card_union_le _ _)
    have h4 : s.card * (4 * n ^ 2) ≤ p ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h' : ((s.card * (4 * n ^ 2) : ℕ) : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at h'
    linarith
  unfold hashProb
  apply hF
  intro ab hab
  obtain ⟨hr, h | h⟩ := (@Finset.mem_filter _ (fun ab : ℕ × ℕ =>
    capL < scanLeft z ℓ p q ab.1 ab.2 ∨ capR < scanRight z τ ℓ w p q ab.1 ab.2)
    (fun _ => Classical.propDecidable _) _ _).mp hab
  · exact mem_union_left _ (mem_filter.mpr ⟨hr, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hr, h⟩)
