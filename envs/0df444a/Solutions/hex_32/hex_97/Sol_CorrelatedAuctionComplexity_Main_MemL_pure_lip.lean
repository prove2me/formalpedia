-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.MemL.pure_lip
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:40:42.889953+00:00
-- url     : https://prove2.me/submissions/710b7e10-9262-4631-853e-5e8ea3b69809

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL

set_option autoImplicit false

open Finset

namespace LIPAux

variable {N B : Type} [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B]

theorem pp_split (p : N → B → ℝ) (j : N) (a : N → B) :
    AGT.profileProb p a = p j (a j) * ∏ l ∈ univ.erase j, p l (a l) := by
  unfold AGT.profileProb
  rw [Finset.mul_prod_erase univ (fun l => p l (a l)) (mem_univ j)]

theorem pp_update (p : N → B → ℝ) (j : N) (r : B → ℝ) (a : N → B) :
    AGT.profileProb (Function.update p j r) a = r (a j) * ∏ l ∈ univ.erase j, p l (a l) := by
  rw [pp_split _ j]
  simp only [Function.update_self]
  congr 1
  apply prod_congr rfl
  intro l hl
  rw [Function.update_of_ne (ne_of_mem_erase hl)]

theorem sum_pp (q : N → B → ℝ) : ∑ a, AGT.profileProb q a = ∏ l, ∑ c, q l c := by
  unfold AGT.profileProb
  rw [Fintype.prod_sum]

theorem sum_pp_update (p : N → B → ℝ) (hp1 : ∀ l, ∑ c, p l c = 1) (j : N) (r : B → ℝ) :
    ∑ a, AGT.profileProb (Function.update p j r) a = ∑ c, r c := by
  rw [sum_pp, ← Finset.mul_prod_erase univ _ (mem_univ j)]
  simp only [Function.update_self]
  rw [prod_congr rfl (g := fun _ => (1 : ℝ)), prod_const_one, mul_one]
  intro l hl
  rw [Function.update_of_ne (ne_of_mem_erase hl), hp1]

theorem sum_pp_one (p : N → B → ℝ) (hp1 : ∀ l, ∑ c, p l c = 1) :
    ∑ a, AGT.profileProb p a = 1 := by
  rw [sum_pp, prod_congr rfl (g := fun _ => (1 : ℝ)), prod_const_one]
  intro l _; exact hp1 l

theorem pp_nonneg (p : N → B → ℝ) (hp : ∀ l c, 0 ≤ p l c) (a : N → B) :
    0 ≤ AGT.profileProb p a := prod_nonneg fun l _ => hp l (a l)

theorem one_step (p : N → B → ℝ) (hp : ∀ l c, 0 ≤ p l c) (hp1 : ∀ l, ∑ c, p l c = 1)
    (j : N) (r : B → ℝ) (f : (N → B) → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    |CorrelatedAuctionComplexity.Main.expectation p f -
      CorrelatedAuctionComplexity.Main.expectation (Function.update p j r) f| ≤ ∑ c, |p j c - r c| := by
  unfold CorrelatedAuctionComplexity.Main.expectation
  rw [← sum_sub_distrib]
  have hW : ∀ a : N → B, 0 ≤ ∏ l ∈ univ.erase j, p l (a l) := fun a => prod_nonneg fun l _ => hp l (a l)
  calc |∑ a, (AGT.profileProb p a * f a - AGT.profileProb (Function.update p j r) a * f a)|
      ≤ ∑ a, |AGT.profileProb p a * f a - AGT.profileProb (Function.update p j r) a * f a| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, AGT.profileProb (Function.update p j (fun c => |p j c - r c|)) a := by
        apply sum_le_sum
        intro a _
        rw [pp_update, pp_split p j, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (hW a)]
        calc |p j (a j) - r (a j)| * (∏ l ∈ univ.erase j, p l (a l)) * |f a|
            ≤ |p j (a j) - r (a j)| * (∏ l ∈ univ.erase j, p l (a l)) * 1 :=
              mul_le_mul_of_nonneg_left (hf a) (mul_nonneg (abs_nonneg _) (hW a))
          _ = _ := by rw [mul_one, pp_update]
    _ = ∑ c, |p j c - r c| := sum_pp_update p hp1 j _

theorem hybrid (p q : N → B → ℝ) (hp : ∀ l c, 0 ≤ p l c) (hp1 : ∀ l, ∑ c, p l c = 1)
    (hq : ∀ l c, 0 ≤ q l c) (hq1 : ∀ l, ∑ c, q l c = 1) (ξ : ℝ)
    (hξ : ∀ l c, |p l c - q l c| ≤ ξ) (f : (N → B) → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    |CorrelatedAuctionComplexity.Main.expectation p f -
      CorrelatedAuctionComplexity.Main.expectation q f| ≤
      (Fintype.card N : ℝ) * (Fintype.card B : ℝ) * ξ := by
  let h : Finset N → N → B → ℝ := fun T l => if l ∈ T then q l else p l
  have hh : ∀ T l c, 0 ≤ h T l c := by
    intro T l c; simp only [h]; split_ifs; exacts [hq l c, hp l c]
  have hh1 : ∀ T l, ∑ c, h T l c = 1 := by
    intro T l; simp only [h]; split_ifs; exacts [hq1 l, hp1 l]
  have key : ∀ T : Finset N, |CorrelatedAuctionComplexity.Main.expectation p f -
      CorrelatedAuctionComplexity.Main.expectation (h T) f| ≤
      (T.card : ℝ) * ((Fintype.card B : ℝ) * ξ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : h ∅ = p := by funext l; simp [h]
      rw [this, sub_self, abs_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
    | insert j T hj ih =>
      have hupd : h (insert j T) = Function.update (h T) j (q j) := by
        funext l
        by_cases hl : l = j
        · subst hl; simp [h]
        · rw [Function.update_of_ne hl]; simp [h, hl]
      have hs := one_step (h T) (hh T) (hh1 T) j (q j) f hf
      have hT : h T j = p j := by funext c; simp [h, hj]
      rw [hT] at hs
      have hsum : ∑ c, |p j c - q j c| ≤ (Fintype.card B : ℝ) * ξ := by
        calc ∑ c, |p j c - q j c| ≤ ∑ _c : B, ξ := sum_le_sum fun c _ => hξ j c
          _ = _ := by simp
      rw [hupd, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      calc _ ≤ |CorrelatedAuctionComplexity.Main.expectation p f -
              CorrelatedAuctionComplexity.Main.expectation (h T) f| +
            |CorrelatedAuctionComplexity.Main.expectation (h T) f -
              CorrelatedAuctionComplexity.Main.expectation (Function.update (h T) j (q j)) f| :=
            abs_sub_le _ _ _
        _ ≤ _ := by linarith
  have := key univ
  have hu : h univ = q := by funext l; simp [h]
  rw [hu, Finset.card_univ] at this
  linarith

theorem frac_aux (x y k : ℚ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hk : 1 ≤ k) :
    |(x - y) / k| ≤ 1 ∧ (y ≤ x → 0 ≤ (x - y) / k ∧ (x - y) / k ≤ 1) ∧ (x < y → (x - y) / k ≤ 0) := by
  have hk0 : (0 : ℚ) < k := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hk0, div_le_one hk0, abs_le]
    constructor <;> linarith
  · intro hle
    refine ⟨div_nonneg (by linarith) hk0.le, ?_⟩
    rw [div_le_one hk0]; linarith
  · intro hlt
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk0.le

/-- payoff bounds -/
theorem payoff_abs {N : Type} [Fintype N] [DecidableEq N] (v b : N → ℚ) (i : N)
    (hv : 0 ≤ v i ∧ v i ≤ 1) (hb : 0 ≤ b i ∧ b i ≤ 1) :
    |CorrelatedAuctionComplexity.Main.singlePayoff Finset.univ v b i| ≤ 1 ∧
    (b i ≤ v i → 0 ≤ CorrelatedAuctionComplexity.Main.singlePayoff Finset.univ v b i ∧
       CorrelatedAuctionComplexity.Main.singlePayoff Finset.univ v b i ≤ 1) ∧
    (v i < b i → CorrelatedAuctionComplexity.Main.singlePayoff Finset.univ v b i ≤ 0) := by
  unfold CorrelatedAuctionComplexity.Main.singlePayoff
  split_ifs with h
  · refine frac_aux _ _ _ hv hb ?_
    rw [Nat.one_le_cast]
    exact Finset.card_pos.mpr ⟨i, by simp only [mem_filter, mem_univ, true_and]; exact fun k _ => h.2 k (mem_univ k)⟩
  · simp

end LIPAux

namespace LIPAux
open CorrelatedAuctionComplexity.Main

variable {n : ℕ}

noncomputable def Ed (A : DFPA (Fin n)) (β : A.Profile) (i : Fin n) (b : A.Bid)
    (d : Fin A.prior.length) : ℝ :=
  expectation (deviation (fun j => β j (A.atomType d j)) i b)
    (fun a => (singlePayoff Finset.univ A.prior[d].value (fun j => (a j).val) i : ℝ))

theorem dev_lot (A : DFPA (Fin n)) (β : A.Profile) (hβ : A.Legal β) (i : Fin n) (b : A.Bid)
    (d : Fin A.prior.length) :
    (∀ l c, 0 ≤ deviation (fun j => β j (A.atomType d j)) i b l c) ∧
    (∀ l, ∑ c, deviation (fun j => β j (A.atomType d j)) i b l c = 1) := by
  constructor
  · intro l c
    unfold deviation
    by_cases hl : l = i
    · subst hl; simp only [Function.update_self]; split_ifs <;> norm_num
    · rw [Function.update_of_ne hl]; exact (hβ l _).1.1 c
  · intro l
    unfold deviation
    by_cases hl : l = i
    · subst hl; simp only [Function.update_self]; simp
    · rw [Function.update_of_ne hl]; exact (hβ l _).1.2

theorem f_bound (A : DFPA (Fin n)) (hwf : A.WellFormed 1) (i : Fin n) (d : Fin A.prior.length)
    (a : Fin n → A.Bid) :
    |(singlePayoff Finset.univ A.prior[d].value (fun j => (a j).val) i : ℝ)| ≤ 1 ∧
    ((a i).val ≤ A.prior[d].value i →
      0 ≤ (singlePayoff Finset.univ A.prior[d].value (fun j => (a j).val) i : ℝ) ∧
      (singlePayoff Finset.univ A.prior[d].value (fun j => (a j).val) i : ℝ) ≤ 1) ∧
    (A.prior[d].value i < (a i).val →
      (singlePayoff Finset.univ A.prior[d].value (fun j => (a j).val) i : ℝ) ≤ 0) := by
  have hv := ((hwf.2.2.2.2.1 A.prior[d] (List.getElem_mem d.isLt)).2 i)
  have hb := hwf.2.2.1 (a i).val (a i).prop
  have H := payoff_abs A.prior[d].value (fun j => (a j).val) i hv hb
  refine ⟨?_, ?_, ?_⟩
  · have := H.1; rw [← Rat.cast_abs]; exact_mod_cast this
  · intro h; have := H.2.1 h; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  · intro h; have := H.2.2 h; exact_mod_cast this

theorem Ed_lip (A : DFPA (Fin n)) (hwf : A.WellFormed 1) (β β' : A.Profile)
    (hβ : A.Legal β) (hβ' : A.Legal β') (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ : ∀ i v b, |β i v b - β' i v b| ≤ ξ)
    (i : Fin n) (b : A.Bid) (d : Fin A.prior.length) :
    |Ed A β i b d - Ed A β' i b d| ≤ (n : ℝ) * (A.bids.card : ℝ) * ξ := by
  have h1 := dev_lot A β hβ i b d
  have h2 := dev_lot A β' hβ' i b d
  have H := hybrid _ _ h1.1 h1.2 h2.1 h2.2 ξ ?_ _ (fun a => (f_bound A hwf i d a).1)
  · simpa [Ed] using H
  · intro l c
    unfold deviation
    by_cases hl : l = i
    · subst hl; simp only [Function.update_self, sub_self, abs_zero]; exact hξ0
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]; exact hξ _ _ _

theorem marginal_nonneg (A : DFPA (Fin n)) (hwf : A.WellFormed 1) (i : Fin n) (v : A.TypeAt i) :
    0 ≤ A.marginal i v := by
  unfold DFPA.marginal
  apply Finset.sum_nonneg
  intro d _
  split_ifs
  · exact_mod_cast (hwf.2.2.2.2.1 A.prior[d] (List.getElem_mem d.isLt)).1.le
  · exact le_rfl

theorem pure_lip_main (A : DFPA (Fin n)) (hwf : A.WellFormed 1) (β β' : A.Profile)
    (hβ : A.Legal β) (hβ' : A.Legal β') (ξ : ℝ) (hξ : ∀ i v b, |β i v b - β' i v b| ≤ ξ)
    (i : Fin n) (v : A.TypeAt i) (b : A.Bid) :
    |A.pureUtility β i v b - A.pureUtility β' i v b| ≤ (n : ℝ) * (A.bids.card : ℝ) * ξ := by
  have hξ0 : 0 ≤ ξ := le_trans (abs_nonneg _) (hξ i v b)
  have hC : 0 ≤ (n : ℝ) * (A.bids.card : ℝ) * ξ := by positivity
  have hm0 := marginal_nonneg A hwf i v
  have hnum : |(∑ d : Fin A.prior.length,
      if A.prior[d].value i = v.val then (A.prior[d].mass : ℝ) * Ed A β i b d else 0) -
      (∑ d : Fin A.prior.length,
      if A.prior[d].value i = v.val then (A.prior[d].mass : ℝ) * Ed A β' i b d else 0)| ≤
      A.marginal i v * ((n : ℝ) * (A.bids.card : ℝ) * ξ) := by
    rw [← Finset.sum_sub_distrib]
    unfold DFPA.marginal
    rw [Finset.sum_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
    intro d _
    split_ifs
    · rw [← mul_sub, abs_mul]
      have hmass : (0 : ℝ) < (A.prior[d].mass : ℝ) := by
        exact_mod_cast (hwf.2.2.2.2.1 A.prior[d] (List.getElem_mem d.isLt)).1
      rw [abs_of_pos hmass]
      exact mul_le_mul_of_nonneg_left (Ed_lip A hwf β β' hβ hβ' ξ hξ0 hξ i b d) hmass.le
    · simp
  unfold DFPA.pureUtility
  rw [← sub_div]
  rcases hm0.eq_or_lt with h | h
  · rw [← h, div_zero, abs_zero]; exact hC
  · rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    unfold Ed at hnum
    linarith

theorem Ed_bounds (A : DFPA (Fin n)) (hwf : A.WellFormed 1) (β : A.Profile) (hβ : A.Legal β)
    (i : Fin n) (b : A.Bid) (d : Fin A.prior.length) :
    (b.val ≤ A.prior[d].value i → 0 ≤ Ed A β i b d ∧ Ed A β i b d ≤ 1) ∧
    (A.prior[d].value i < b.val → Ed A β i b d ≤ 0) := by
  have hl := dev_lot A β hβ i b d
  have hz : ∀ a : Fin n → A.Bid, a i ≠ b →
      AGT.profileProb (deviation (fun j => β j (A.atomType d j)) i b) a = 0 := by
    intro a ha
    rw [pp_split _ i]
    unfold deviation
    simp [Function.update_self, ha]
  unfold Ed expectation
  refine ⟨fun hle => ⟨?_, ?_⟩, fun hlt => ?_⟩
  · apply Finset.sum_nonneg
    intro a _
    by_cases ha : a i = b
    · exact mul_nonneg (pp_nonneg _ hl.1 a) ((f_bound A hwf i d a).2.1 (by rw [ha]; exact hle)).1
    · rw [hz a ha, zero_mul]
  · calc _ ≤ ∑ a, AGT.profileProb (deviation (fun j => β j (A.atomType d j)) i b) a := by
          apply Finset.sum_le_sum
          intro a _
          by_cases ha : a i = b
          · have := ((f_bound A hwf i d a).2.1 (by rw [ha]; exact hle)).2
            calc _ ≤ AGT.profileProb (deviation (fun j => β j (A.atomType d j)) i b) a * 1 :=
                  mul_le_mul_of_nonneg_left this (pp_nonneg _ hl.1 a)
              _ = _ := mul_one _
          · rw [hz a ha, zero_mul]
      _ = 1 := sum_pp_one _ hl.2
  · apply Finset.sum_nonpos
    intro a _
    by_cases ha : a i = b
    · exact mul_nonpos_of_nonneg_of_nonpos (pp_nonneg _ hl.1 a)
        ((f_bound A hwf i d a).2.2 (by rw [ha]; exact hlt))
    · rw [hz a ha, zero_mul]

theorem pure_bounds_main (A : DFPA (Fin n)) (hwf : A.WellFormed 1) (β : A.Profile)
    (hβ : A.Legal β) (i : Fin n) (v : A.TypeAt i) (b : A.Bid) :
    (b.val ≤ v.val → 0 ≤ A.pureUtility β i v b ∧ A.pureUtility β i v b ≤ 1) ∧
    (v.val < b.val → A.pureUtility β i v b ≤ 0) := by
  have hm0 := marginal_nonneg A hwf i v
  have hmass : ∀ d : Fin A.prior.length, (0 : ℝ) < (A.prior[d].mass : ℝ) := fun d => by
    exact_mod_cast (hwf.2.2.2.2.1 A.prior[d] (List.getElem_mem d.isLt)).1
  unfold DFPA.pureUtility
  change (b.val ≤ v.val → 0 ≤ (∑ d : Fin A.prior.length,
      if A.prior[d].value i = v.val then (A.prior[d].mass : ℝ) * Ed A β i b d else 0) / A.marginal i v ∧
      (∑ d : Fin A.prior.length,
      if A.prior[d].value i = v.val then (A.prior[d].mass : ℝ) * Ed A β i b d else 0) / A.marginal i v ≤ 1) ∧
    (v.val < b.val → (∑ d : Fin A.prior.length,
      if A.prior[d].value i = v.val then (A.prior[d].mass : ℝ) * Ed A β i b d else 0) / A.marginal i v ≤ 0)
  refine ⟨fun hle => ⟨?_, ?_⟩, fun hlt => ?_⟩
  · apply div_nonneg _ hm0
    apply Finset.sum_nonneg
    intro d _
    split_ifs with hd
    · exact mul_nonneg (hmass d).le ((Ed_bounds A hwf β hβ i b d).1 (by rw [hd]; exact hle)).1
    · exact le_rfl
  · apply div_le_one_of_le₀ _ hm0
    unfold DFPA.marginal
    apply Finset.sum_le_sum
    intro d _
    split_ifs with hd
    · have := ((Ed_bounds A hwf β hβ i b d).1 (by rw [hd]; exact hle)).2
      calc _ ≤ (A.prior[d].mass : ℝ) * 1 := mul_le_mul_of_nonneg_left this (hmass d).le
        _ = _ := mul_one _
    · exact le_rfl
  · apply div_nonpos_of_nonpos_of_nonneg _ hm0
    apply Finset.sum_nonpos
    intro d _
    split_ifs with hd
    · exact mul_nonpos_of_nonneg_of_nonpos (hmass d).le
        ((Ed_bounds A hwf β hβ i b d).2 (by rw [hd]; exact hlt))
    · exact le_rfl

end LIPAux

open CorrelatedAuctionComplexity.Main in
theorem solution {n : ℕ} (A : DFPA (Fin n)) (hwf : A.WellFormed 1) (β β' : A.Profile)
    (hβ : A.Legal β) (hβ' : A.Legal β') (ξ : ℝ) (hξ : ∀ i v b, |β i v b - β' i v b| ≤ ξ)
    (i : Fin n) (v : A.TypeAt i) (b : A.Bid) :
    |A.pureUtility β i v b - A.pureUtility β' i v b| ≤ (n : ℝ) * (A.bids.card : ℝ) * ξ :=
  LIPAux.pure_lip_main A hwf β β' hβ hβ' ξ hξ i v b
