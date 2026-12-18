-- Prove2me | solution 1 for AutobidShopping.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:38:57.127755+00:00
-- url     : https://prove2.me/submissions/448254a1-d678-4f6b-b1b0-52d133377dd7

import Theorems.hex_96.hex_c8.Thm_AutobidShopping_claim_4
import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_b3.hex_f3.Def_AutobidShopping_PoASets

open AutobidShopping Filter Topology
private theorem layer {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (a : Alloc n m) :
    welfare v c a = ∑ k : Fin K, (c k - ctr c (k+1)) *
      ∑ x ∈ topSet a (k+1), v x := by
  classical
  have coeff (t : ℕ) : (∑ k : Fin K, if t ≤ k.val then c k - ctr c (k+1) else 0) = ctr c t := by
    let f := fun j => ctr c (max t j)
    have step (k : Fin K) : (if t ≤ k.val then c k - ctr c (k+1) else 0) =
        f k - f (k+1) := by
      by_cases h : t ≤ k.val
      · simp only [if_pos h, f, max_eq_right h, max_eq_right (by omega : t ≤ k.val+1)]
        simp [ctr]
      · simp [f, h, max_eq_left (by omega : k.val ≤ t), max_eq_left (by omega : k.val+1 ≤ t)]
    simp_rw [step]
    rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
    simp only [f, max_eq_left (Nat.zero_le t)]
    rw [show ctr c (max t K) = 0 by simp [ctr]]
    simp
  unfold welfare bidderValue
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [topSet, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp a]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Equiv.symm_apply_apply, Nat.lt_succ_iff]
  rw [← coeff t]
  simp only [Finset.sum_mul, ite_mul, zero_mul]

private theorem flat {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (a : Alloc n m) :
    welfare v c a = ∑ t : Fin (n*m), ctr c t * v (a t) := by
  unfold welfare bidderValue
  rw [Finset.sum_comm]
  simp

private theorem decreasing {K : ℕ} {c : Fin K → ℝ} (hc : Antitone c) (hn : ∀ i, 0 ≤ c i) :
    Antitone (ctr c) := by
  intro s t h
  unfold ctr
  split <;> split
  · exact hc h
  · omega
  · apply hn
  · rfl

private theorem optimal {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ)
    (hI : IsInstance v c) (o : Alloc n m) (ho : IsValid v o) : welfare v c o = optWelfare v c := by
  apply le_antisymm (Finset.le_sup' _ (Finset.mem_univ o))
  apply Finset.sup'_le
  intro a _
  have hc : Antitone (fun t : Fin (n*m) => ctr c t) :=
    fun _ _ h => decreasing hI.2.2.1 (fun i => (hI.2.2.2 i).1) h
  have hv : Antitone (fun t => v (o t)) := fun _ _ h => ho _ _ h
  simpa [flat] using (hc.monovary hv).sum_mul_comp_perm_le_sum_mul (σ := a.trans o.symm)


private theorem card_prefix {n m : ℕ} (d : Alloc n m) (k : ℕ) :
    (topSet d k).card = (Finset.univ.filter fun t : Fin (n*m) => t.val < k).card := by
  apply Finset.card_bij' (fun x _ => d.symm x) (fun t _ => d t)
  all_goals simp [topSet]

private theorem match_diff {ι : Type*} [DecidableEq ι] (S T : Finset ι) (h : S.card = T.card) :
    Nonempty (↥(S \ T) ≃ ↥(T \ S)) := by
  apply Fintype.card_eq.mp
  simp only [Fintype.card_coe]
  have h₁ := Finset.card_sdiff_add_card_inter S T
  have h₂ := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at h₂
  omega

private theorem prefix_best {n m : ℕ} (b : Item n m → ℝ) (d : Alloc n m) (hd : IsValid b d)
    (k : ℕ) (S : Finset (Item n m)) (hc : S.card = (topSet d k).card) :
    ∑ x ∈ S, b x ≤ ∑ x ∈ topSet d k, b x := by
  classical
  let T := topSet d k
  obtain ⟨e⟩ := match_diff S T hc
  have h : ∑ x ∈ S \ T, b x ≤ ∑ y ∈ T \ S, b y := by
    rw [← Finset.sum_coe_sort (S \ T) b, ← Finset.sum_coe_sort (T \ S) b, ← e.sum_comp (fun y => b y.val)]
    apply Finset.sum_le_sum
    intro x _
    have hx := (Finset.mem_sdiff.mp x.property).2
    have hy := (Finset.mem_sdiff.mp (e x).property).1
    simp only [T,topSet,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hx hy
    simpa using hd (d.symm (e x).val) (d.symm x.val) (Fin.le_def.mpr (hy.le.trans hx))
  change _ ≤ ∑ y ∈ T, b y
  rw [← S.sum_inter_add_sum_sdiff T, ← T.sum_inter_add_sum_sdiff S, Finset.inter_comm T S]
  linarith

private theorem vcg_prefix {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m) (ha : IsValid (uniformBids α v) a)
    (k : ℕ) :
    ∑ y ∈ topSet (optAlloc v a) k \ topSet a k, v y ≤
      ∑ i : Fin n, ((∑ y ∈ topSet (optAlloc (removeBidder (uniformBids α v) i) a) k,
        removeBidder (uniformBids α v) i y) - ∑ y ∈ topSet a k, removeBidder (uniformBids α v) i y) := by
  classical
  let b := uniformBids α v
  let S := topSet a k
  let T := topSet (optAlloc v a) k
  obtain ⟨e⟩ := match_diff T S ((card_prefix _ _).trans (card_prefix _ _).symm)
  let owner := fun y : ↥(T \ S) => (e y).val.1
  have each (i : Fin n) :
      ∑ y : ↥(T \ S), (if owner y = i then v y.val else 0) ≤
      (∑ y ∈ topSet (optAlloc (removeBidder b i) a) k, removeBidder b i y) -
        ∑ y ∈ S, removeBidder b i y := by
    let U := Finset.univ.filter (fun y : ↥(T \ S) => owner y = i)
    let Y := U.image (fun y => y.val)
    let X := U.image (fun y => (e y).val)
    have inj : Function.Injective (fun y => (e y).val) := Subtype.val_injective.comp e.injective
    have hXS : X ⊆ S := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_sdiff.mp (e y).property).1
    have hd : Disjoint (S \ X) Y := by
      apply Finset.disjoint_left.mpr
      intro y hy h
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_sdiff.mp z.property).2 (Finset.mem_sdiff.mp hy).1
    let d := optAlloc (removeBidder b i) a
    have valid : IsValid (removeBidder b i) d := fun _ _ h =>
      Tuple.monotone_sort (fun t => OrderDual.toDual (removeBidder b i (a t))) h
    have hc : ((S \ X) ∪ Y).card = (topSet d k).card := by
      rw [Finset.card_union_of_disjoint hd,Finset.card_sdiff_of_subset hXS]
      have h1 : X.card = U.card := Finset.card_image_of_injective _ inj
      have h2 : Y.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
      have h3 := Finset.card_le_card hXS
      have h4 : S.card = (topSet d k).card := (card_prefix _ _).trans (card_prefix _ _).symm
      omega
    have best := prefix_best _ d valid k _ hc
    rw [Finset.sum_union hd] at best
    have xzero : ∑ x ∈ X, removeBidder b i x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact if_pos (Finset.mem_filter.mp hy).2
    have orig := Finset.sum_sdiff hXS (f := removeBidder b i)
    have ys : ∑ y ∈ U, v y.val ≤ ∑ x ∈ Y, removeBidder b i x := by
      rw [Finset.sum_image Subtype.val_injective.injOn]
      apply Finset.sum_le_sum
      intro y hy
      have ne := claim_4 v c hI α (fun j => zero_lt_one.trans_le (hα j)) a ha k
        (e y) (e y).property y y.property
      have hi := (Finset.mem_filter.mp hy).2
      change (e y).val.1 = i at hi
      change (e y).val.1 ≠ y.val.1 at ne
      rw [hi] at ne
      rw [removeBidder, if_neg ne.symm]
      exact le_mul_of_one_le_left (hI.1 _) (hα _)
    change (∑ y : ↥(T \ S), if owner y = i then v y.val else 0) ≤ _ - _
    rw [← Finset.sum_filter]
    linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each i)
  rw [Finset.sum_comm] at hs
  simpa only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_coe_sort] using hs

theorem solution {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) :
    ∃ aopt : Alloc n m, welfare v c aopt = optWelfare v c ∧
      ∑ k : Fin K, (c k - ctr c ((k : ℕ) + 1)) *
          ∑ x ∈ topSet aopt ((k : ℕ) + 1) \ topSet a ((k : ℕ) + 1), v x ≤
        revenue Mechanism.VCG c (uniformBids α v) a := by
  classical
  let b := uniformBids α v
  let o := optAlloc v a
  have ho : IsValid v o := fun _ _ h => Tuple.monotone_sort (fun t => OrderDual.toDual (v (a t))) h
  refine ⟨o,optimal v c hI o ho,?_⟩
  have each (i : Fin n) : vcgPayment c b a i =
      ∑ k : Fin K, (c k - ctr c (k+1)) * (
      (∑ x ∈ topSet (optAlloc (removeBidder b i) a) (k+1), removeBidder b i x) -
      ∑ x ∈ topSet a (k+1), removeBidder b i x) := by
    let r := removeBidder b i
    let d := optAlloc r a
    have hdr : IsValid r d := fun _ _ h => Tuple.monotone_sort (fun t => OrderDual.toDual (r (a t))) h
    have hbest : optBidWelfareWithout c b i = welfare r c d := by
      rw [← show optWelfare r c = optBidWelfareWithout c b i by simp [optWelfare,optBidWelfareWithout,bidWelfare,flat,r]]
      symm
      apply le_antisymm (Finset.le_sup' _ (Finset.mem_univ d))
      apply Finset.sup'_le
      intro q _
      have hc : Antitone (fun t : Fin (n*m) => ctr c t) :=
        fun _ _ h => decreasing hI.2.2.1 (fun j => (hI.2.2.2 j).1) h
      have hv : Antitone (fun t => r (d t)) := fun _ _ h => hdr _ _ h
      simpa [flat] using (hc.monovary hv).sum_mul_comp_perm_le_sum_mul (σ := q.trans d.symm)
    have hother : othersBidWelfare c b a i = welfare r c a := by
      simp only [othersBidWelfare, flat,r,removeBidder,mul_ite,mul_zero,ite_not]
    rw [vcgPayment,hbest,hother,layer,layer,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact (mul_sub ..).symm
  change _ ≤ ∑ i, vcgPayment c b a i
  simp_rw [each]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left (vcg_prefix v c hI α hα a ha _)
  exact sub_nonneg.mpr (by
    have h := decreasing hI.2.2.1 (fun i => (hI.2.2.2 i).1) (Nat.le_succ k.val)
    simpa [ctr] using h)
