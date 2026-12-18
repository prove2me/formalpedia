-- Prove2me | solution 1 for ShapleyFair.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:53:37.016806+00:00
-- url     : https://prove2.me/submissions/5171f33f-c725-4e87-94ab-25148693e685

import Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel


open Finset

namespace SFAux

/-- rank of `j` among `A` under the arrival order `π`. -/
def rk {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  (A.filter (fun l => π l < π j)).card

lemma rk_swap {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hi : i ∈ A) (hj : j ∈ A) :
    rk A ((Equiv.swap i j).trans π) i = rk A π j := by
  unfold rk
  have : A.filter (fun l => π (Equiv.swap i j l) < π j) =
      (A.filter (fun l => π l < π j)).map (Equiv.swap i j).toEmbedding := by
    ext l
    simp only [mem_filter, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hl, h⟩
      refine ⟨Equiv.swap i j l, ⟨?_, h⟩, by simp⟩
      rcases eq_or_ne l i with rfl | h1
      · simpa using hj
      rcases eq_or_ne l j with rfl | h2
      · simpa using hi
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rintro ⟨l', ⟨hl', h⟩, rfl⟩
      refine ⟨?_, by simpa using h⟩
      rcases eq_or_ne l' i with rfl | h1
      · simpa using hj
      rcases eq_or_ne l' j with rfl | h2
      · simpa using hi
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  rw [this, card_map]

lemma rk_injOn {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    Set.InjOn (rk A π) A := by
  intro j hj j' hj' h
  by_contra hne
  have key : ∀ a b, a ∈ A → b ∈ A → π a < π b → rk A π a < rk A π b := by
    intro a b ha hb hab
    unfold rk
    apply card_lt_card
    refine ⟨fun l hl => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans hab⟩
    · have := hsub (show a ∈ A.filter (fun l => π l < π b) by simp [ha, hab])
      simp at this
  rcases lt_trichotomy (π j) (π j') with h1 | h1 | h1
  · exact absurd h (key _ _ hj hj' h1).ne
  · exact hne (π.injective h1)
  · exact absurd h.symm (key _ _ hj' hj h1).ne

lemma rk_lt {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (j : Fin n) (hj : j ∈ A) :
    rk A π j < A.card := by
  unfold rk
  apply card_lt_card
  refine ⟨filter_subset _ _, fun hsub => ?_⟩
  have := hsub hj
  simp at this

lemma image_rk {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    A.image (rk A π) = range A.card := by
  apply eq_of_subset_of_card_le
  · intro r hr
    simp only [mem_image] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    simpa using rk_lt A π j hj
  · rw [card_image_of_injOn (rk_injOn A π), card_range]

lemma card_filter_rk_eq_one {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (r : ℕ)
    (hr : r < A.card) : (A.filter (fun j => rk A π j = r)).card = 1 := by
  rw [card_eq_one]
  have : r ∈ A.image (rk A π) := by rw [image_rk]; simpa using hr
  simp only [mem_image] at this
  obtain ⟨j, hj, hjr⟩ := this
  refine ⟨j, ?_⟩
  ext l
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hl, hlr⟩
    exact rk_injOn A π hl hj (hlr.trans hjr.symm)
  · rintro rfl; exact ⟨hj, hjr⟩

/-- The key counting lemma: the rank of `i` among `A` is uniform. -/
theorem card_rk_eq {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) (r : ℕ)
    (hr : r < A.card) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π i = r)).card * A.card =
      n.factorial := by
  have hj : ∀ j ∈ A, (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π j = r)).card =
      (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π i = r)).card := by
    intro j hjA
    apply card_bij (fun π _ => (Equiv.swap i j).trans π)
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      rw [rk_swap A π i j hi hjA, hπ]
    · intro π _ π' _ h
      ext l
      have := congrArg (fun f : Equiv.Perm (Fin n) => f (Equiv.swap i j l)) h
      simp at this; rw [this]
    · intro π hπ
      refine ⟨(Equiv.swap i j).trans π, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hπ ⊢
        rw [← rk_swap A _ i j hi hjA]
        convert hπ using 2
        ext l; simp
      · ext l; simp
  have hsum : ∑ j ∈ A, (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π j = r)).card =
      n.factorial := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter, card_filter_rk_eq_one A _ r hr]
    simp [Fintype.card_perm]
  rw [sum_congr rfl hj, sum_const, smul_eq_mul] at hsum
  rw [mul_comm]; exact hsum

end SFAux

open Finset ShapleyFair

namespace SFAux

theorem sum_rk {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) (g : ℕ → ℝ) :
    (∑ π : Equiv.Perm (Fin n), g (rk A π i)) * A.card =
      n.factorial * ∑ c ∈ range A.card, g c := by
  rw [← sum_fiberwise_of_maps_to (g := fun π => rk A π i) (t := range A.card)
    (fun π _ => by simpa using rk_lt A π i hi)]
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_congr rfl (fun π (hπ : π ∈ univ.filter (fun π => rk A π i = c)) => by
    rw [(mem_filter.1 hπ).2]), sum_const, nsmul_eq_mul]
  have h' : ((univ.filter (fun π : Equiv.Perm (Fin n) => rk A π i = c)).card : ℝ) * A.card
      = n.factorial := by exact_mod_cast card_rk_eq A i hi c (by simpa using hc)
  linear_combination (g c) * h'

lemma tele (A : ℕ → ℝ) (i : ℕ) : ∀ N, i ≤ N →
    ∑ t ∈ range N, (if i ≤ t then A t - A (t+1) else 0) = A i - A N := by
  intro N hN
  induction N with
  | zero => simp_all
  | succ N ih =>
    rcases Nat.lt_or_ge N i with h | h
    · have hi : i = N + 1 := by omega
      subst hi
      rw [sum_eq_zero]; · simp
      intro t ht; simp at ht; rw [if_neg (by omega)]
    · rw [sum_range_succ, ih h, if_pos h]; ring

lemma closed_sum {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    ∑ t : Fin n, (if i ≤ t then a t - nextValue a t else 0) = a i := by
  set A : ℕ → ℝ := fun k => if h : k < n then a ⟨k, h⟩ else 0 with hA
  have h1 : ∀ t : Fin n, (if i ≤ t then a t - nextValue a t else 0) =
      (fun k : ℕ => if i.1 ≤ k then A k - A (k+1) else 0) t.1 := by
    intro t
    simp only [hA, dif_pos t.2, nextValue, Fin.le_def]
  rw [sum_congr rfl (fun t _ => h1 t), Fin.sum_univ_eq_sum_range
    (fun k : ℕ => if i.1 ≤ k then A k - A (k+1) else 0) n, tele A i.1 n i.2.le]
  simp [hA]

lemma icv_eq {n : ℕ} (a : Fin n → ℝ) (ha : Antitone a) (S : Finset (Fin n)) :
    itemCoalitionValue a S =
      ∑ t, (a t - nextValue a t) * (if ∃ j ∈ S, j ≤ t then 1 else 0) := by
  unfold itemCoalitionValue
  split_ifs with hS
  · subst hS; simp
  · have hne : S.Nonempty := nonempty_iff_ne_empty.2 hS
    set j0 := S.min' hne
    have hg : IsGreatest {w : ℝ | ∃ i ∈ S, w = a i} (a j0) := by
      refine ⟨⟨j0, S.min'_mem hne, rfl⟩, ?_⟩
      rintro w ⟨j, hj, rfl⟩
      exact ha (S.min'_le j hj)
    rw [hg.csSup_eq, ← closed_sum a j0]
    refine sum_congr rfl fun t _ => ?_
    have : (∃ j ∈ S, j ≤ t) ↔ j0 ≤ t := by
      constructor
      · rintro ⟨j, hj, hjt⟩; exact (S.min'_le j hj).trans hjt
      · intro h; exact ⟨j0, S.min'_mem hne, h⟩
    by_cases h : j0 ≤ t
    · rw [if_pos h, if_pos (this.2 h)]; ring
    · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]; ring

lemma ind_diff {n : ℕ} (π : Equiv.Perm (Fin n)) (i t : Fin n) :
    ((if ∃ j ∈ insert i (predecessors π i), j ≤ t then (1:ℝ) else 0) -
      (if ∃ j ∈ predecessors π i, j ≤ t then 1 else 0)) =
      if i ≤ t ∧ rk (Iic t) π i = 0 then 1 else 0 := by
  have hrk : rk (Iic t) π i = 0 ↔ ¬ ∃ j ∈ predecessors π i, j ≤ t := by
    unfold rk predecessors
    rw [card_eq_zero, filter_eq_empty_iff]
    simp only [mem_Iic, not_lt, mem_filter, mem_univ, true_and, not_exists, not_and]
    constructor
    · intro h x hx hc; exact absurd (h hc) (not_le.2 hx)
    · intro h x hx; by_contra hc; exact h x (not_le.1 hc) hx
  by_cases h1 : ∃ j ∈ predecessors π i, j ≤ t
  · have h2 : ∃ j ∈ insert i (predecessors π i), j ≤ t := by
      obtain ⟨j, hj, hjt⟩ := h1; exact ⟨j, mem_insert_of_mem hj, hjt⟩
    rw [if_pos h1, if_pos h2, if_neg (fun h => (hrk.1 h.2) h1)]; ring
  · rw [if_neg h1]
    by_cases hit : i ≤ t
    · rw [if_pos ⟨i, mem_insert_self _ _, hit⟩, if_pos ⟨hit, hrk.2 h1⟩]; ring
    · have h2 : ¬ ∃ j ∈ insert i (predecessors π i), j ≤ t := by
        rintro ⟨j, hj, hjt⟩
        rcases mem_insert.1 hj with rfl | hj
        · exact hit hjt
        · exact h1 ⟨j, hj, hjt⟩
      rw [if_neg h2, if_neg (fun h => hit h.1)]; ring

theorem lemma_4_2_aux {n : ℕ} (a : Fin n → ℝ) (hsorted : Antitone a) :
    ∀ i, itemShapley a i = itemShapleyClosedForm a i := by
  intro i
  unfold itemShapley itemShapleyClosedForm
  have hm : ∀ π, itemMarginal a π i = ∑ t, (a t - nextValue a t) *
      (if i ≤ t ∧ rk (Iic t) π i = 0 then 1 else 0) := by
    intro π
    unfold itemMarginal
    rw [icv_eq a hsorted, icv_eq a hsorted, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← ind_diff, mul_sub]
  simp_rw [hm]
  rw [sum_comm, Fintype.card_perm, Fintype.card_fin, sum_div]
  refine sum_congr rfl fun t _ => ?_
  by_cases hit : i ≤ t
  · rw [if_pos (show i.1 ≤ t.1 from hit)]
    have hs := sum_rk (Iic t) i (by simpa using hit) (fun c => if c = 0 then (1:ℝ) else 0)
    simp only [Fin.card_Iic] at hs
    have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hsum1 : ∑ c ∈ range (t.1 + 1), (if c = 0 then (1:ℝ) else 0) = 1 := by
      rw [sum_ite_eq']; simp
    rw [hsum1, mul_one] at hs
    simp_rw [← mul_sum]
    have : ∑ π : Equiv.Perm (Fin n), (if i ≤ t ∧ rk (Iic t) π i = 0 then (1:ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin n), (if rk (Iic t) π i = 0 then (1:ℝ) else 0) := by
      refine sum_congr rfl fun π _ => ?_
      simp [hit]
    rw [this]
    have hS : (∑ π : Equiv.Perm (Fin n), if rk (Iic t) π i = 0 then (1:ℝ) else 0) =
        n.factorial / ((t.1:ℝ)+1) := by
      rw [eq_div_iff (by positivity)]; push_cast at hs; exact hs
    rw [hS]; field_simp
  · rw [if_neg (show ¬ i.1 ≤ t.1 from hit)]
    simp [hit]

end SFAux

open Finset ShapleyFair

namespace SFAux

lemma icv_eq_sup' {n : ℕ} (b : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    itemCoalitionValue b S = S.sup' hS b := by
  unfold itemCoalitionValue
  rw [if_neg (nonempty_iff_ne_empty.1 hS)]
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨j, hj, h⟩ := exists_mem_eq_sup' hS b
    exact ⟨j, hj, h⟩
  · rintro w ⟨j, hj, rfl⟩
    exact le_sup' b hj

lemma icv_empty {n : ℕ} (b : Fin n → ℝ) : itemCoalitionValue b ∅ = 0 := by
  simp [itemCoalitionValue]

lemma icv_nonneg {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (S : Finset (Fin n)) :
    0 ≤ itemCoalitionValue b S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [icv_empty]
  · rw [icv_eq_sup' b S hS]
    obtain ⟨j, hj⟩ := hS
    exact (hb j).trans (le_sup' b hj)

lemma icv_insert {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (i : Fin n) (S : Finset (Fin n)) :
    itemCoalitionValue b (insert i S) = max (b i) (itemCoalitionValue b S) := by
  rw [icv_eq_sup' b _ (insert_nonempty i S)]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [icv_empty, hb i]
  · rw [sup'_insert hS, icv_eq_sup' b S hS]

lemma itemMarginal_eq {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (π : Equiv.Perm (Fin n))
    (i : Fin n) : itemMarginal b π i =
      max (b i) (itemCoalitionValue b (predecessors π i)) -
        itemCoalitionValue b (predecessors π i) := by
  unfold itemMarginal; rw [icv_insert b hb]

lemma itemShapley_nonneg {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (i : Fin n) :
    0 ≤ itemShapley b i := by
  unfold itemShapley
  apply div_nonneg _ (by positivity)
  apply sum_nonneg; intro π _
  rw [itemMarginal_eq b hb]; linarith [le_max_right (b i) (itemCoalitionValue b (predecessors π i))]

lemma itemShapley_zero {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (i : Fin n) (h : b i = 0) :
    itemShapley b i = 0 := by
  unfold itemShapley
  rw [sum_eq_zero, zero_div]
  intro π _
  rw [itemMarginal_eq b hb, h, max_eq_right (icv_nonneg b hb _)]; ring

/-- The welfare of a linear instance separates over items. -/
lemma lin_cv {n m : ℕ} (a : Fin n → Fin m → ℝ) (S : Finset (Fin n)) :
    coalitionValue (linearInstance a) S = ∑ e, itemCoalitionValue (fun j => a j e) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [coalitionValue, groupWelfare, icv_empty]
  unfold coalitionValue groupWelfare
  rw [if_neg (nonempty_iff_ne_empty.1 hS)]
  simp_rw [icv_eq_sup' _ S hS]
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · choose j hjS hj using fun e => exists_mem_eq_sup' hS (fun j => a j e)
    refine ⟨fun i e => if i = j e then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i _ e; dsimp only; split_ifs <;> norm_num
    · intro i hi; ext e
      have : i ≠ j e := fun h => hi (h ▸ hjS e)
      simp [this]
    · intro e; rw [sum_ite_eq' S (j e) (fun _ => (1:ℝ)), if_pos (hjS e)]; rfl
    · simp only [linearInstance]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [hj e]
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq' S (j e) (fun i => a i e), if_pos (hjS e)]
  · rintro w ⟨z, hz1, _, hz3, rfl⟩
    simp only [linearInstance]
    rw [sum_comm]
    refine sum_le_sum fun e _ => ?_
    calc ∑ i ∈ S, z i e * a i e ≤ ∑ i ∈ S, z i e * S.sup' hS (fun j => a j e) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_sup' (fun j => a j e) hi)
            (hz1 i hi e).1
      _ = S.sup' hS (fun j => a j e) := by rw [← sum_mul, hz3 e]; simp [fullBundle]

theorem additivity {n m : ℕ} (a : Fin n → Fin m → ℝ) :
    ∀ i, shapleyValue (linearInstance a) i = ∑ e, itemShapley (fun j => a j e) i := by
  intro i
  unfold shapleyValue itemShapley marginalContribution itemMarginal
  simp_rw [lin_cv, ← sum_sub_distrib]
  rw [sum_comm, sum_div]

theorem obs44 {n m : ℕ} (a : Fin n → Fin m → ℝ) (α : ℝ) (hα : 1 ≤ α) (x : Allocation n m)
    (hitem : ∀ i e, x i e * a i e ≥ itemShapley (fun j => a j e) i / α) :
    IsSVF (linearInstance a) α x := by
  refine ⟨hα, fun i => ?_⟩
  rw [additivity, sum_div]
  exact sum_le_sum fun e _ => hitem i e

/-! relabeling invariance -/

lemma icv_comp {n : ℕ} (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    itemCoalitionValue (b ∘ σ) S = itemCoalitionValue b (S.map σ.toEmbedding) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [icv_empty]
  · rw [icv_eq_sup' _ S hS, icv_eq_sup' _ _ (hS.map), sup'_map]; rfl

lemma pred_comp {n : ℕ} (σ π : Equiv.Perm (Fin n)) (i : Fin n) :
    predecessors (σ.symm.trans π) (σ i) = (predecessors π i).map σ.toEmbedding := by
  ext x
  simp only [predecessors, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  constructor
  · intro h; exact ⟨σ.symm x, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; simpa using hy

theorem itemShapley_comp {n : ℕ} (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    itemShapley (b ∘ σ) i = itemShapley b (σ i) := by
  unfold itemShapley
  congr 1
  have h : ∀ π, itemMarginal (b ∘ σ) π i = itemMarginal b (σ.symm.trans π) (σ i) := by
    intro π
    unfold itemMarginal
    rw [icv_comp, icv_comp, pred_comp, map_insert]; rfl
  simp_rw [h]
  exact Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ (fun π => by
    simp [Equiv.Perm.mul_def]; rfl)

end SFAux

open Finset ShapleyFair

namespace SFAux

/-- The generic per-item ratio. -/
noncomputable def RT {n : ℕ} (b : Fin n → ℝ) : ℝ :=
  ∑ i, if b i = 0 then 0 else itemShapley b i / b i

lemma itemRatio_eq {n m : ℕ} (a : Fin n → Fin m → ℝ) (e : Fin m) :
    itemRatio a e = RT (fun j => a j e) := rfl

lemma RT_comp {n : ℕ} (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : RT (b ∘ σ) = RT b := by
  unfold RT
  simp_rw [itemShapley_comp]
  exact Equiv.sum_comp σ (fun i => if b i = 0 then 0 else itemShapley b i / b i)

lemma RT_nonneg_term {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (i : Fin n) :
    0 ≤ (if b i = 0 then 0 else itemShapley b i / b i) := by
  split_ifs
  · exact le_rfl
  · exact div_nonneg (itemShapley_nonneg b hb i) (hb i)

lemma RT_nonneg {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) : 0 ≤ RT b :=
  sum_nonneg fun i _ => RT_nonneg_term b hb i

/-- The Section 4 algorithm is feasible and `α`-SVF as soon as every per-item ratio is `≤ α`. -/
theorem linearAlg_svf {n m : ℕ} (hn : 0 < n) (a : Fin n → Fin m → ℝ) (ha : ∀ i e, 0 ≤ a i e)
    (α : ℝ) (hα : 1 ≤ α) (hR : ∀ e, itemRatio a e ≤ α) :
    Feasible (linearAlgAllocation a) ∧ IsSVF (linearInstance a) α (linearAlgAllocation a) := by
  have hb : ∀ e, ∀ i, 0 ≤ (fun j => a j e) i := fun e i => ha i e
  have hterm_le : ∀ i e, (if a i e = 0 then 0 else itemShapley (fun j => a j e) i / a i e) ≤
      itemRatio a e := by
    intro i e
    rw [itemRatio_eq, RT]
    exact single_le_sum (f := fun i => if (fun j => a j e) i = 0 then 0 else
      itemShapley (fun j => a j e) i / (fun j => a j e) i)
      (fun j _ => RT_nonneg_term _ (hb e) j) (mem_univ i)
  have hRnn : ∀ e, 0 ≤ itemRatio a e := fun e => RT_nonneg _ (hb e)
  have hφ0 : ∀ e, itemRatio a e = 0 → ∀ i, itemShapley (fun j => a j e) i = 0 := by
    intro e h0 i
    by_cases hai : a i e = 0
    · exact itemShapley_zero _ (hb e) i hai
    · have h1 := hterm_le i e
      rw [h0, if_neg hai] at h1
      have h2 := div_nonneg (itemShapley_nonneg _ (hb e) i) (ha i e)
      have h3 : itemShapley (fun j => a j e) i / a i e = 0 := le_antisymm h1 h2
      rcases div_eq_zero_iff.1 h3 with h | h
      · exact h
      · exact absurd h hai
  set i0 : Fin n := ⟨0, hn⟩
  have hx_nn : ∀ i e, 0 ≤ linearAlgAllocation a i e := by
    intro i e
    unfold linearAlgAllocation
    split_ifs <;> first | norm_num | skip
    exact div_nonneg (itemShapley_nonneg _ (hb e) i)
      (mul_nonneg (ha i e) (hRnn e))
  refine ⟨⟨fun i e => ⟨hx_nn i e, ?_⟩, fun e => ?_⟩, ?_⟩
  · unfold linearAlgAllocation
    by_cases h1 : itemRatio a e = 0
    · rw [if_pos h1]; split_ifs <;> norm_num
    rw [if_neg h1]
    by_cases h4 : a i e = 0
    · rw [if_pos h4]; norm_num
    · rw [if_neg h4]
      have := hterm_le i e
      rw [if_neg h4] at this
      rw [div_le_one (mul_pos (lt_of_le_of_ne (ha i e) (Ne.symm h4))
        (lt_of_le_of_ne (hRnn e) (Ne.symm h1)))]
      rw [div_le_iff₀ (lt_of_le_of_ne (ha i e) (Ne.symm h4))] at this
      linarith
  · unfold linearAlgAllocation
    by_cases h1 : itemRatio a e = 0
    · simp only [h1, if_true]
      have : ∀ i : Fin n, (if i.1 = 0 then (1:ℝ) else 0) = if i = i0 then 1 else 0 := by
        intro i; congr 1; simp [i0, Fin.ext_iff]
      rw [sum_congr rfl (fun i _ => this i), sum_ite_eq']; simp
    · simp only [h1, if_false]
      have hpos : 0 < itemRatio a e := lt_of_le_of_ne (hRnn e) (Ne.symm h1)
      have : ∀ i, (if a i e = 0 then (0:ℝ) else
          itemShapley (fun j => a j e) i / (a i e * itemRatio a e)) =
          (if a i e = 0 then 0 else itemShapley (fun j => a j e) i / a i e) / itemRatio a e := by
        intro i; split_ifs <;> [simp; rw [div_div]]
      rw [sum_congr rfl (fun i _ => this i), ← sum_div]
      rw [show (∑ i, if a i e = 0 then (0:ℝ) else itemShapley (fun j => a j e) i / a i e) =
        itemRatio a e from rfl, div_self h1]
  · apply obs44 a α hα
    intro i e
    unfold linearAlgAllocation
    by_cases h1 : itemRatio a e = 0
    · rw [hφ0 e h1 i, zero_div]
      simp only [h1, if_true]
      split_ifs <;> simp [ha i e]
    · simp only [h1, if_false]
      by_cases hai : a i e = 0
      · rw [if_pos hai, itemShapley_zero _ (hb e) i hai]; simp
      · rw [if_neg hai]
        have hpos : 0 < itemRatio a e := lt_of_le_of_ne (hRnn e) (Ne.symm h1)
        have hapos : 0 < a i e := lt_of_le_of_ne (ha i e) (Ne.symm hai)
        have : itemShapley (fun j => a j e) i / (a i e * itemRatio a e) * a i e =
            itemShapley (fun j => a j e) i / itemRatio a e := by field_simp
        rw [ge_iff_le, this]
        exact div_le_div_of_nonneg_left (itemShapley_nonneg _ (hb e) i) hpos (hR e)

/-! Bounds for sorted columns. -/

lemma next_nonneg {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (t : Fin n) :
    0 ≤ nextValue c t := by
  unfold nextValue; split_ifs <;> simp [hc]

lemma next_le {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Antitone c) (t : Fin n) :
    nextValue c t ≤ c t := by
  unfold nextValue; split_ifs with h
  · exact hs (show t ≤ ⟨t.1 + 1, h⟩ from Fin.le_def.2 (by simp))
  · exact hc t

lemma CF_eq {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    itemShapleyClosedForm c i = ∑ t, if i ≤ t then (c t - nextValue c t) / (t.1 + 1 : ℝ) else 0 := by
  unfold itemShapleyClosedForm; rfl

lemma RT_sorted_le_harm {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Antitone c) :
    RT c ≤ ∑ i : Fin n, 1 / ((i.1 : ℝ) + 1) := by
  unfold RT
  refine sum_le_sum fun i _ => ?_
  split_ifs with h0
  · positivity
  · have hcpos : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm h0)
    rw [lemma_4_2_aux c hs, CF_eq, div_le_iff₀ hcpos]
    calc (∑ t, if i ≤ t then (c t - nextValue c t) / (t.1 + 1 : ℝ) else 0)
        ≤ ∑ t, if i ≤ t then (c t - nextValue c t) / (i.1 + 1 : ℝ) else 0 := by
          refine sum_le_sum fun t _ => ?_
          split_ifs with hit
          · apply div_le_div_of_nonneg_left (by linarith [next_le c hc hs t]) (by positivity)
            have : (i.1:ℝ) ≤ t.1 := by exact_mod_cast hit
            linarith
          · exact le_rfl
      _ = (∑ t, if i ≤ t then (c t - nextValue c t) else 0) / (i.1 + 1 : ℝ) := by
          rw [sum_div]; refine sum_congr rfl fun t _ => ?_; split_ifs <;> simp
      _ = 1 / ((i.1:ℝ) + 1) * c i := by rw [closed_sum]; ring

lemma RT_sorted_le_drop {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Antitone c) :
    RT c ≤ ∑ t, if c t = 0 then 0 else (c t - nextValue c t) / c t := by
  unfold RT
  have h1 : ∀ i, (if c i = 0 then 0 else itemShapley c i / c i) =
      ∑ t, (if c i = 0 then 0 else if i ≤ t then (c t - nextValue c t) / ((t.1 + 1 : ℝ) * c i)
        else 0) := by
    intro i
    split_ifs with h
    · simp
    · rw [lemma_4_2_aux c hs, CF_eq, sum_div]
      refine sum_congr rfl fun t _ => ?_
      split_ifs <;> simp [div_div]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  by_cases hct : c t = 0
  · have hn0 : nextValue c t = 0 :=
      le_antisymm (hct ▸ next_le c hc hs t) (next_nonneg c hc t)
    rw [if_pos hct]
    apply le_of_eq; apply sum_eq_zero; intro i _
    split_ifs <;> simp [hct, hn0]
  · rw [if_neg hct]
    have hctpos : 0 < c t := lt_of_le_of_ne (hc t) (Ne.symm hct)
    have hδ : 0 ≤ c t - nextValue c t := by linarith [next_le c hc hs t]
    calc (∑ i, if c i = 0 then (0:ℝ) else if i ≤ t then
          (c t - nextValue c t) / ((t.1 + 1 : ℝ) * c i) else 0)
        ≤ ∑ i, if i ≤ t then (c t - nextValue c t) / ((t.1 + 1 : ℝ) * c t) else 0 := by
          refine sum_le_sum fun i _ => ?_
          by_cases hit : i ≤ t
          · have hci : c t ≤ c i := hs hit
            have hcipos : 0 < c i := lt_of_lt_of_le hctpos hci
            rw [if_neg hcipos.ne', if_pos hit, if_pos hit]
            apply div_le_div_of_nonneg_left hδ (by positivity)
            exact mul_le_mul_of_nonneg_left hci (by positivity)
          · rw [if_neg hit]; split_ifs <;> exact le_rfl
      _ = (c t - nextValue c t) / c t := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have : (univ.filter (fun i : Fin n => i ≤ t)).card = t.1 + 1 := by
            rw [← Fin.card_Iic]; congr 1; ext; simp
          rw [this]; push_cast
          field_simp

lemma drop_le_count {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ t, if c t = 0 then 0 else (c t - nextValue c t) / c t) ≤
      ((univ.filter (fun t => c t ≠ 0 ∧ c t ≠ nextValue c t)).card : ℝ) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases h0 : c t = 0
  · rw [if_pos h0, if_neg (fun h => h.1 h0)]
  · rw [if_neg h0]
    by_cases h1 : c t = nextValue c t
    · rw [if_neg (fun h => h.2 h1), h1]; simp
    · rw [if_pos ⟨h0, h1⟩]
      have hpos : 0 < c t := lt_of_le_of_ne (hc t) (Ne.symm h0)
      rw [div_le_iff₀ hpos]; push_cast; linarith [next_nonneg c hc t]

end SFAux

open Finset ShapleyFair

namespace SFAux

lemma harm_le {n : ℕ} : ∑ i : Fin n, 1 / ((i.1 : ℝ) + 1) ≤ Real.log n + 1 := by
  have h := harmonic_le_one_add_log n
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((i : ℝ) + 1)) n]
  have : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ range n, 1 / ((i : ℝ) + 1) := by
    simp [harmonic]
  linarith

lemma drop_le_gamma {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Antitone c)
    (γ : ℝ) (hγ : 1 ≤ γ) (hratio : ∀ i j, c j ≠ 0 → c i ≤ γ * c j) :
    (∑ t, if c t = 0 then 0 else (c t - nextValue c t) / c t) ≤ Real.log γ + 1 := by
  have hlogγ : 0 ≤ Real.log γ := Real.log_nonneg hγ
  by_cases hall : ∀ t, c t = 0
  · rw [sum_eq_zero (fun t _ => by rw [if_pos (hall t)])]; linarith
  push Not at hall
  set P := univ.filter (fun t : Fin n => c t ≠ 0)
  have hP : P.Nonempty := by obtain ⟨t, ht⟩ := hall; exact ⟨t, by simp [P, ht]⟩
  obtain ⟨j0, hj0P, hj0⟩ := exists_mem_eq_inf' hP c
  set mm := P.inf' hP c with hmm
  have hj0ne : c j0 ≠ 0 := (mem_filter.1 hj0P).2
  have hmpos : 0 < mm := by rw [hj0]; exact lt_of_le_of_ne (hc j0) (Ne.symm hj0ne)
  have hmle : ∀ t, c t ≠ 0 → mm ≤ c t := fun t ht => inf'_le c (by simp [P, ht])
  set L : Fin n → ℝ := fun t => Real.log (max (c t) mm) - Real.log mm
  have hnextL : ∀ t, nextValue L t = Real.log (max (nextValue c t) mm) - Real.log mm := by
    intro t; unfold nextValue; split_ifs
    · rfl
    · rw [max_eq_right hmpos.le]; ring
  -- termwise bound
  have hterm : ∀ t, (if c t = 0 then 0 else (c t - nextValue c t) / c t) ≤
      (L t - nextValue L t) + (if c t ≠ 0 ∧ nextValue c t = 0 then 1 else 0) := by
    intro t
    rw [hnextL]
    simp only [L]
    have hn0 := next_nonneg c hc t
    have hnle := next_le c hc hs t
    by_cases hct : c t = 0
    · have : nextValue c t = 0 := le_antisymm (hct ▸ hnle) hn0
      simp [hct, this, L]
    · have hctpos : 0 < c t := lt_of_le_of_ne (hc t) (Ne.symm hct)
      have hmc : max (c t) mm = c t := max_eq_left (hmle t hct)
      rw [if_neg hct]
      by_cases hnx : nextValue c t = 0
      · rw [if_pos ⟨hct, hnx⟩, hnx, hmc, max_eq_right hmpos.le, sub_zero, div_self hct]
        have : Real.log mm ≤ Real.log (c t) := Real.log_le_log hmpos (hmle t hct)
        linarith
      · rw [if_neg (fun h => hnx h.2), add_zero]
        have hnpos : 0 < nextValue c t := lt_of_le_of_ne hn0 (Ne.symm hnx)
        -- nextValue is some c (t+1) ≠ 0
        have hmn : mm ≤ nextValue c t := by
          unfold nextValue at hnx ⊢
          split_ifs at hnx ⊢ with h
          · exact hmle _ hnx
          · exact absurd rfl hnx
        rw [hmc, max_eq_left hmn]
        have key := Real.one_sub_inv_le_log_of_pos (div_pos hctpos hnpos)
        rw [Real.log_div hctpos.ne' hnpos.ne', inv_div] at key
        have : (c t - nextValue c t) / c t = 1 - nextValue c t / c t := by
          field_simp
        linarith
  have hcount : (∑ t, if c t ≠ 0 ∧ nextValue c t = 0 then (1:ℝ) else 0) ≤ 1 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (univ.filter (fun t => c t ≠ 0 ∧ nextValue c t = 0)).card ≤ 1 := by
      rw [card_le_one]
      intro t ht t' ht'
      simp only [mem_filter, mem_univ, true_and] at ht ht'
      by_contra hne
      have key : ∀ u v : Fin n, (c u ≠ 0 ∧ nextValue c u = 0) → c v ≠ 0 → u < v → False := by
        intro u v hu hv huv
        have h1 : u.1 + 1 < n := by have := v.2; omega
        have : nextValue c u = c ⟨u.1 + 1, h1⟩ := by simp [nextValue, h1]
        have h2 : c v ≤ c ⟨u.1 + 1, h1⟩ := hs (Fin.le_def.2 (by simp; omega))
        have h3 := hc v
        have : c v = 0 := by linarith [hu.2]
        exact hv this
      rcases lt_or_gt_of_ne hne with h | h
      · exact key t t' ht ht'.1 h
      · exact key t' t ht' ht.1 h
    exact_mod_cast this
  have htele : ∑ t, (L t - nextValue L t) = L ⟨0, hn⟩ := by
    rw [← closed_sum L ⟨0, hn⟩]
    refine sum_congr rfl fun t _ => ?_
    rw [if_pos (Fin.le_def.2 (Nat.zero_le _))]
  have hL0 : L ⟨0, hn⟩ ≤ Real.log γ := by
    simp only [L]
    have h1 : c ⟨0, hn⟩ ≤ γ * mm := by rw [hj0]; exact hratio _ _ hj0ne
    have h2 : max (c ⟨0, hn⟩) mm ≤ γ * mm := max_le h1 (by nlinarith)
    have h3 : 0 < max (c ⟨0, hn⟩) mm := lt_of_lt_of_le hmpos (le_max_right _ _)
    have := Real.log_le_log h3 h2
    rw [Real.log_mul (by linarith) hmpos.ne'] at this
    linarith
  calc _ ≤ ∑ t, ((L t - nextValue L t) + (if c t ≠ 0 ∧ nextValue c t = 0 then 1 else 0)) :=
        sum_le_sum fun t _ => hterm t
    _ = L ⟨0, hn⟩ + ∑ t, (if c t ≠ 0 ∧ nextValue c t = 0 then (1:ℝ) else 0) := by
        rw [sum_add_distrib, htele]
    _ ≤ Real.log γ + 1 := by linarith

/-- Sorting a column. -/
lemma exists_sort {n : ℕ} (b : Fin n → ℝ) : ∃ σ : Equiv.Perm (Fin n), Antitone (b ∘ σ) := by
  refine ⟨Tuple.sort (fun i => -b i), fun i j hij => ?_⟩
  have := Tuple.monotone_sort (fun i => -b i) hij
  simp only [Function.comp] at this ⊢
  linarith

theorem itemRatio_le_log_n {n m : ℕ} (a : Fin n → Fin m → ℝ) (ha : ∀ i e, 0 ≤ a i e) (e : Fin m) :
    itemRatio a e ≤ Real.log n + 1 := by
  obtain ⟨σ, hσ⟩ := exists_sort (fun j => a j e)
  rw [itemRatio_eq, ← RT_comp _ σ]
  exact (RT_sorted_le_harm _ (fun i => ha _ e) hσ).trans harm_le

theorem itemRatio_le_gamma {n m : ℕ} (hn : 0 < n) (a : Fin n → Fin m → ℝ)
    (ha : ∀ i e, 0 ≤ a i e) (γ : ℝ) (hγ : RatioBound a γ) (e : Fin m) :
    itemRatio a e ≤ Real.log γ + 1 := by
  obtain ⟨σ, hσ⟩ := exists_sort (fun j => a j e)
  rw [itemRatio_eq, ← RT_comp _ σ]
  refine (RT_sorted_le_drop _ (fun i => ha _ e) hσ).trans
    (drop_le_gamma hn _ (fun i => ha _ e) hσ γ hγ.1 fun i j hj => hγ.2 e (σ i) (σ j) hj)

theorem itemRatio_le_types {n m : ℕ} (a : Fin n → Fin m → ℝ)
    (ha : ∀ i e, 0 ≤ a i e) (e : Fin m) :
    itemRatio a e ≤ typeCount a := by
  obtain ⟨σ, hσ⟩ := exists_sort (fun j => a j e)
  rw [itemRatio_eq, ← RT_comp _ σ]
  set c := (fun j => a j e) ∘ σ
  have hc : ∀ i, 0 ≤ c i := fun i => ha _ e
  refine (RT_sorted_le_drop c hc hσ).trans ((drop_le_count c hc).trans ?_)
  unfold typeCount
  exact_mod_cast card_le_card_of_injOn (fun t => a (σ t)) (fun t _ => by simp) (by
    intro t ht t' ht' h
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at ht ht'
    have hct : c t = c t' := by simp only [c, Function.comp]; exact congrFun h e
    by_contra hne
    have key : ∀ u v : Fin n, c u ≠ nextValue c u → c u = c v → u < v → False := by
      intro u v hu huv h
      have h1 : u.1 + 1 < n := by have := v.2; omega
      have hnu : nextValue c u = c ⟨u.1 + 1, h1⟩ := by simp [nextValue, h1]
      have h2 : c v ≤ c ⟨u.1 + 1, h1⟩ := hσ (Fin.le_def.2 (by simp; omega))
      have h3 : c ⟨u.1 + 1, h1⟩ ≤ c u := hσ (Fin.le_def.2 (by simp))
      exact hu (by rw [hnu]; linarith)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key t t' ht.2 hct h
    · exact key t' t ht'.2 hct.symm h)

lemma cost_bound : ∃ c d : ℕ, ∀ n m : ℕ, linearAlgCost n m ≤ c * (n + m + 1) ^ d := by
  refine ⟨11, 3, fun n m => ?_⟩
  unfold linearAlgCost
  have h1 : m ≤ n + m + 1 := by omega
  have h2 : n * n + 8 * n + 2 ≤ 11 * (n + m + 1) ^ 2 := by nlinarith
  calc m * (n * n + 8 * n + 2) ≤ (n + m + 1) * (11 * (n + m + 1) ^ 2) := Nat.mul_le_mul h1 h2
    _ = 11 * (n + m + 1) ^ 3 := by ring

end SFAux

open Finset ShapleyFair

namespace SFAux

/-- In a single-item linear instance, `α ≥ Σ_i ϕ_i / v_i` for any feasible `α`-SVF allocation. -/
theorem RT_le_of_svf {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (x : Allocation n 1) (α : ℝ)
    (hx : Feasible x) (hs : IsSVF (linearInstance fun i (_ : Fin 1) => c i) α x) : RT c ≤ α := by
  have hα : 0 < α := lt_of_lt_of_le one_pos hs.1
  have hterm : ∀ i, (if c i = 0 then 0 else itemShapley c i / c i) ≤ α * x i 0 := by
    intro i
    have hxi := (hx.1 i 0).1
    split_ifs with h0
    · positivity
    · have hcpos : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm h0)
      have h := hs.2 i
      rw [additivity] at h
      simp only [linearInstance, Fin.sum_univ_one] at h
      rw [div_le_iff₀ hcpos]
      rw [div_le_iff₀ hα] at h
      linarith
  calc RT c ≤ ∑ i, α * x i 0 := sum_le_sum fun i _ => hterm i
    _ = α := by rw [← mul_sum, hx.2 0, mul_one]

lemma CF_ge_term {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Antitone c) (i t : Fin n)
    (hit : i ≤ t) : (c t - nextValue c t) / (t.1 + 1 : ℝ) ≤ itemShapleyClosedForm c i := by
  rw [CF_eq]
  have := single_le_sum (f := fun t => if i ≤ t then (c t - nextValue c t) / (t.1 + 1 : ℝ) else 0)
    (fun t _ => by
      split_ifs
      · exact div_nonneg (by linarith [next_le c hc hs t]) (by positivity)
      · exact le_rfl) (mem_univ t)
  simpa [hit] using this

lemma RT_sorted_pos {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (hs : Antitone c) :
    RT c = ∑ i, itemShapleyClosedForm c i / c i := by
  unfold RT
  refine sum_congr rfl fun i _ => ?_
  rw [if_neg (hc i).ne', lemma_4_2_aux c hs]

/-! ### The `k`-type family -/

lemma ftv_eq {k n : ℕ} (j : Fin n) :
    fewTypeHardValue k j = (2:ℝ) ^ (k - (Nat.log 2 (j.1 + 1) + 1)) := by
  unfold fewTypeHardValue; rw [Nat.log2_eq_log_two]

lemma ftv_anti (k n : ℕ) : Antitone (fun j : Fin n => fewTypeHardValue k j) := by
  intro i j hij
  simp only [ftv_eq]
  apply pow_le_pow_right₀ (by norm_num)
  have : Nat.log 2 (i.1 + 1) ≤ Nat.log 2 (j.1 + 1) := Nat.log_mono_right (by
    have := Fin.le_def.1 hij; omega)
  omega

lemma log_two_range {r s : ℕ} (h1 : 2 ^ s ≤ r) (h2 : r < 2 ^ (s+1)) : Nat.log 2 r = s := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by have := Nat.one_le_two_pow (n := s); omega⟩)]
  exact ⟨h1, h2⟩

lemma sum_groups (j : ℕ) :
    ∑ r ∈ range (2 ^ j - 1), (1:ℝ) / 2 ^ (Nat.log 2 (r + 1) + 2) = j / 4 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 2 ^ j - 1 ≤ 2 ^ (j+1) - 1 := by
      have := Nat.one_le_two_pow (n := j); rw [pow_succ]; omega
    rw [← sum_range_add_sum_Ico _ h1, ih]
    have : ∀ r ∈ Ico (2 ^ j - 1) (2 ^ (j+1) - 1),
        (1:ℝ) / 2 ^ (Nat.log 2 (r + 1) + 2) = 1 / 2 ^ (j + 2) := by
      intro r hr
      simp only [mem_Ico] at hr
      have := Nat.one_le_two_pow (n := j)
      rw [log_two_range (r := r+1) (s := j) (by omega) (by rw [pow_succ] at hr ⊢; omega)]
    rw [sum_congr rfl this, sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hc : 2 ^ (j+1) - 1 - (2 ^ j - 1) = 2 ^ j := by
      have := Nat.one_le_two_pow (n := j); rw [pow_succ]; omega
    rw [hc]; push_cast
    field_simp; ring

theorem fewType_lower (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) :
    (k : ℝ) / 4 ≤ RT (fun j : Fin n => fewTypeHardValue k j) := by
  set c := fun j : Fin n => fewTypeHardValue k j with hcdef
  have hcpos : ∀ i, 0 < c i := fun i => by simp only [hcdef, ftv_eq]; positivity
  have hs := ftv_anti k n
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.one_le_two_pow) hn
  have hk1 : 2 ^ (k-1) * 2 = 2 ^ k := by rw [← pow_succ]; congr 1; omega
  rw [RT_sorted_pos c hcpos hs]
  set f : ℕ → ℝ := fun r => if Nat.log 2 (r + 1) + 2 ≤ k then 1 / 2 ^ (Nat.log 2 (r + 1) + 2)
    else 1 / n
  have hf : ∀ i : Fin n, f i.1 ≤ itemShapleyClosedForm c i / c i := by
    intro i
    set s := Nat.log 2 (i.1 + 1) with hsdef
    have hi1 : i.1 + 1 < 2 ^ (s+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hi2 : 2 ^ s ≤ i.1 + 1 := Nat.pow_log_le_self 2 (by omega)
    simp only [f, ← hsdef]
    split_ifs with hA
    · -- case A
      have hs1 : 2 ^ (s + 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have ht : 2 ^ (s+1) - 2 < n := by omega
      have ht1 : 2 ^ (s+1) - 2 + 1 < n := by omega
      set t : Fin n := ⟨2 ^ (s+1) - 2, ht⟩
      have hit : i ≤ t := Fin.le_def.2 (by simp [t]; omega)
      have hct : c t = 2 ^ (k - (s + 1)) := by
        simp only [hcdef, ftv_eq, t]
        rw [log_two_range (s := s) (by rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega)
          (by omega)]
      have hnt : nextValue c t = 2 ^ (k - (s + 2)) := by
        simp only [nextValue, t, dif_pos ht1, hcdef, ftv_eq]
        rw [log_two_range (s := s+1) (by omega) (by rw [pow_succ 2 (s+1)]; omega)]
      have hci : c i = 2 ^ (k - (s + 1)) := by simp only [hcdef, ftv_eq, ← hsdef]
      have hge := CF_ge_term c (fun i => (hcpos i).le) hs i t hit
      rw [hct, hnt] at hge
      rw [hci, le_div_iff₀ (by positivity)]
      refine le_trans ?_ hge
      have he : k - (s + 1) = (k - (s + 2)) + 1 := by omega
      have htv : ((t.1 : ℝ) + 1) = 2 ^ (s+1) - 1 := by
        simp only [t]; rw [Nat.cast_sub (by have := Nat.one_le_two_pow (n := s); rw [pow_succ]; omega)]
        push_cast; ring
      rw [htv, he]
      have e1 : (2:ℝ) ^ (k - (s + 2) + 1) = 2 * 2^(k-(s+2)) := by rw [pow_succ]; ring
      have e2 : (2:ℝ) ^ (s + 2) = 4 * 2^s := by rw [pow_add]; norm_num; ring
      have e3 : (2:ℝ) ^ (s + 1) = 2 * 2^s := by rw [pow_succ]; ring
      rw [e1, e2, e3]
      have hQ1 : (1:ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
      have hP : (0:ℝ) < 2 ^ (k - (s + 2)) := by positivity
      calc 1 / (4 * 2 ^ s) * (2 * 2 ^ (k - (s + 2))) = (2:ℝ) ^ (k - (s + 2)) / (2 * 2^s) := by
            field_simp; ring
        _ ≤ (2:ℝ) ^ (k - (s + 2)) / (2 * 2^s - 1) :=
            div_le_div_of_nonneg_left hP.le (by linarith) (by linarith)
        _ = (2 * 2 ^ (k - (s + 2)) - 2 ^ (k - (s + 2))) / (2 * 2 ^ s - 1) := by ring
    · -- case B
      have hci : c i = 1 := by
        simp only [hcdef, ftv_eq, ← hsdef]; rw [show k - (s + 1) = 0 by omega]; simp
      set t : Fin n := ⟨n - 1, by omega⟩
      have hit : i ≤ t := Fin.le_def.2 (by simp [t]; omega)
      have hct : c t = 1 := by
        simp only [hcdef, ftv_eq, t]
        have : s ≤ Nat.log 2 (n - 1 + 1) := Nat.log_mono_right (by omega)
        rw [show k - (Nat.log 2 (n - 1 + 1) + 1) = 0 by omega]; simp
      have hnt : nextValue c t = 0 := by simp [nextValue, t]; omega
      have hge := CF_ge_term c (fun i => (hcpos i).le) hs i t hit
      rw [hct, hnt] at hge
      rw [hci, div_one]
      refine le_trans (le_of_eq ?_) hge
      simp only [t]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  calc (k:ℝ) / 4 ≤ ∑ r ∈ range n, f r := ?_
    _ = ∑ i : Fin n, f i.1 := (Fin.sum_univ_eq_sum_range f n).symm
    _ ≤ _ := sum_le_sum fun i _ => hf i
  have hN0 : 2 ^ (k - 1) - 1 ≤ n := by omega
  rw [← sum_range_add_sum_Ico _ hN0]
  have h1 : ∑ r ∈ range (2 ^ (k - 1) - 1), f r = ((k - 1 : ℕ) : ℝ) / 4 := by
    rw [← sum_groups (k-1)]
    refine sum_congr rfl fun r hr => ?_
    simp only [mem_range] at hr
    simp only [f]
    rw [if_pos]
    have : Nat.log 2 (r + 1) < k - 1 := Nat.log_lt_of_lt_pow (by omega) (by omega)
    omega
  have h2 : ∑ r ∈ Ico (2 ^ (k - 1) - 1) n, f r = ((n - (2 ^ (k-1) - 1) : ℕ) : ℝ) / n := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ) / n), sum_const, Nat.card_Ico, nsmul_eq_mul]
    · ring
    intro r hr
    simp only [mem_Ico] at hr
    simp only [f]
    rw [if_neg]
    have : k - 1 ≤ Nat.log 2 (r + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  rw [h1, h2]
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  have h3 : (1:ℝ) / 2 ≤ ((n - (2 ^ (k-1) - 1) : ℕ) : ℝ) / n := by
    rw [le_div_iff₀ hnR]
    have : n ≤ 2 * (n - (2 ^ (k-1) - 1)) := by omega
    have : (n:ℝ) ≤ 2 * ((n - (2 ^ (k-1) - 1) : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h4 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
  rw [h4]; linarith

end SFAux

open Finset ShapleyFair

namespace SFAux

theorem fewType_count (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) :
    typeCount (fun (i : Fin n) (_ : Fin 1) => fewTypeHardValue k i) = k := by
  unfold typeCount
  have h1 : (univ.image (fun (i : Fin n) (_ : Fin 1) => fewTypeHardValue k i)) =
      (univ.image (fun i : Fin n => fewTypeHardValue k i)).image (fun v (_ : Fin 1) => v) := by
    rw [image_image]; rfl
  rw [h1, card_image_of_injective _ (fun v w h => congrFun h 0)]
  have h2 : univ.image (fun i : Fin n => fewTypeHardValue k i) =
      (range k).image (fun j : ℕ => (2:ℝ) ^ j) := by
    ext v
    simp only [mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, by omega, (ftv_eq i).symm⟩
    · rintro ⟨j, hj, rfl⟩
      have hs : 2 ^ (k - 1 - j) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hk1 : 2 ^ (k-1) * 2 = 2 ^ k := by rw [← pow_succ]; congr 1; omega
      refine ⟨⟨2 ^ (k - 1 - j) - 1, by have := Nat.one_le_two_pow (n := k - 1 - j); omega⟩, ?_⟩
      rw [ftv_eq]
      simp only
      rw [Nat.sub_add_cancel (Nat.one_le_two_pow), Nat.log_pow (by norm_num)]
      congr 1; omega
  rw [h2, card_image_of_injective _ (pow_right_injective₀ (by norm_num) (by norm_num)), card_range]

/-! ### The `γ` family -/

lemma ghv_eq {g n : ℕ} (i : Fin n) :
    gammaHardValue g i = if i.1 + 1 ≤ g then (g : ℝ) / (i.1 + 1 : ℝ) else 1 := rfl

lemma ghv_ge_one {g n : ℕ} (i : Fin n) : 1 ≤ gammaHardValue g i := by
  rw [ghv_eq]; split_ifs with h
  · rw [le_div_iff₀ (by positivity)]; simp; exact_mod_cast h
  · exact le_rfl

lemma ghv_le {g n : ℕ} (hg : 1 ≤ g) (i : Fin n) : gammaHardValue g i ≤ g := by
  rw [ghv_eq]; split_ifs with h
  · rw [div_le_iff₀ (by positivity)]
    have : (0:ℝ) ≤ i.1 := by positivity
    have : (0:ℝ) ≤ g := by positivity
    nlinarith
  · exact_mod_cast hg

lemma ghv_anti (g n : ℕ) : Antitone (fun i : Fin n => gammaHardValue g i) := by
  intro i j hij
  have hij' : i.1 ≤ j.1 := hij
  simp only [ghv_eq]
  by_cases hj : j.1 + 1 ≤ g
  · rw [if_pos hj, if_pos (by omega)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast (by omega : i.1 + 1 ≤ j.1 + 1)
  · rw [if_neg hj]
    by_cases hi : i.1 + 1 ≤ g
    · rw [if_pos hi, le_div_iff₀ (by positivity)]; simp; exact_mod_cast hi
    · rw [if_neg hi]

lemma gauss (N : ℕ) : ∑ r ∈ range N, ((r : ℝ) + 1) = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

theorem gamma_lower (n g : ℕ) (hg : 1 ≤ g) (hgn : g ≤ n) :
    harmonicReal (g - 1) / 2 ≤ RT (fun i : Fin n => gammaHardValue g i) := by
  set c := fun i : Fin n => gammaHardValue g i with hcdef
  have hcpos : ∀ i, 0 < c i := fun i => lt_of_lt_of_le one_pos (ghv_ge_one i)
  have hs := ghv_anti g n
  rw [RT_sorted_pos c hcpos hs]
  set w : Fin n → Fin n → ℝ := fun i t => if i ≤ t ∧ t.1 + 2 ≤ g then
    ((i.1 : ℝ) + 1) / (((t.1:ℝ) + 1) ^ 2 * ((t.1 : ℝ) + 2)) else 0
  have hstep : ∀ i, ∑ t, w i t ≤ itemShapleyClosedForm c i / c i := by
    intro i
    by_cases hi : i.1 + 2 ≤ g
    · have hci : c i = (g:ℝ) / (i.1 + 1 : ℝ) := by
        show gammaHardValue g i = _; rw [ghv_eq, if_pos (by omega)]
      rw [hci, le_div_iff₀ (div_pos (by exact_mod_cast hg) (by positivity)), CF_eq, sum_mul]
      refine sum_le_sum fun t _ => ?_
      simp only [w]
      have hδ : 0 ≤ (c t - nextValue c t) / ((t.1:ℝ) + 1) :=
        div_nonneg (sub_nonneg.2 (next_le c (fun i => (hcpos i).le) hs t)) (by positivity)
      by_cases h1 : i ≤ t
      · rw [if_pos h1]
        by_cases h2 : t.1 + 2 ≤ g
        · rw [if_pos ⟨h1, h2⟩]
          have ht1 : t.1 + 1 < n := by omega
          have hct : c t = (g:ℝ) / (t.1 + 1 : ℝ) := by
            show gammaHardValue g t = _; rw [ghv_eq, if_pos (by omega)]
          have hnt : nextValue c t = (g:ℝ) / (t.1 + 2 : ℝ) := by
            simp only [nextValue, dif_pos ht1, hcdef, ghv_eq]
            rw [if_pos (by simp; omega)]; push_cast; ring
          rw [hct, hnt]
          have hgpos : (0:ℝ) < g := by exact_mod_cast hg
          apply le_of_eq
          field_simp
          ring
        · rw [if_neg (fun h => h2 h.2), zero_mul]; exact hδ
      · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
    · have : ∀ t : Fin n, w i t = 0 := by
        intro t; simp only [w]; rw [if_neg]; intro h
        have := Fin.le_def.1 h.1; omega
      rw [sum_congr rfl (fun t _ => this t), sum_const_zero]
      have hCF : 0 ≤ itemShapleyClosedForm c i := by
        rw [CF_eq]; refine sum_nonneg fun t _ => ?_
        split_ifs
        · exact div_nonneg (sub_nonneg.2 (next_le c (fun i => (hcpos i).le) hs t)) (by positivity)
        · exact le_rfl
      exact div_nonneg hCF (hcpos i).le
  refine le_trans ?_ (sum_le_sum fun i _ => hstep i)
  rw [sum_comm]
  have hcol : ∀ t : Fin n, ∑ i, w i t =
      if t.1 + 2 ≤ g then 1 / (2 * ((t.1 : ℝ) + 1)) else 0 := by
    intro t
    simp only [w]
    split_ifs with ht
    · have : ∀ i : Fin n, (if i ≤ t ∧ t.1 + 2 ≤ g then
          ((i.1 : ℝ) + 1) / (((t.1:ℝ) + 1) ^ 2 * ((t.1 : ℝ) + 2)) else 0) =
          (fun r : ℕ => if r ≤ t.1 then ((r : ℝ) + 1) / (((t.1:ℝ) + 1) ^ 2 * ((t.1 : ℝ) + 2))
            else 0) i.1 := by
        intro i
        by_cases h : i ≤ t
        · rw [if_pos ⟨h, ht⟩]; dsimp only; rw [if_pos (Fin.le_def.1 h)]
        · rw [if_neg (fun h' => h h'.1)]; dsimp only; rw [if_neg (fun h' => h (Fin.le_def.2 h'))]
      rw [sum_congr rfl (fun (i : Fin n) _ => this i)]
      rw [Fin.sum_univ_eq_sum_range
        (fun r : ℕ => if r ≤ t.1 then ((r : ℝ) + 1) / (((t.1:ℝ) + 1) ^ 2 * ((t.1 : ℝ) + 2))
            else 0) n, ← sum_filter]
      have hf : (range n).filter (fun r => r ≤ t.1) = range (t.1 + 1) := by
        ext r; simp; have := t.2; omega
      rw [hf, ← sum_div, gauss]
      push_cast
      field_simp
      ring
    · apply sum_eq_zero; intro i _; rw [if_neg (fun h => ht h.2)]
  rw [sum_congr rfl (fun t _ => hcol t)]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => if r + 2 ≤ g then 1 / (2 * ((r : ℝ) + 1)) else 0) n,
    ← sum_filter]
  have hf : (range n).filter (fun r => r + 2 ≤ g) = range (g - 1) := by
    ext r; simp; omega
  rw [hf, harmonicReal, sum_div]
  refine le_of_eq (sum_congr rfl fun r _ => ?_)
  field_simp

theorem gamma_ratio (n g : ℕ) (hg : 1 ≤ g) :
    RatioBound (fun (i : Fin n) (_ : Fin 1) => gammaHardValue g i) g := by
  refine ⟨by exact_mod_cast hg, fun e i j _ => ?_⟩
  have h1 := ghv_le (n := n) hg i
  have h2 := ghv_ge_one (g := g) j
  have : (0:ℝ) ≤ g := by positivity
  nlinarith

theorem gamma_witness (n g : ℕ) (hg : 1 ≤ g) (hgn : g ≤ n) :
    ∃ i j : Fin n, (fun (i : Fin n) (_ : Fin 1) => gammaHardValue g i) j 0 ≠ 0 ∧
      (fun (i : Fin n) (_ : Fin 1) => gammaHardValue g i) i 0 =
        (g : ℝ) * (fun (i : Fin n) (_ : Fin 1) => gammaHardValue g i) j 0 := by
  refine ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, ?_, ?_⟩
  · exact (lt_of_lt_of_le one_pos (ghv_ge_one _)).ne'
  · simp only [ghv_eq]
    rw [if_pos (by simp; omega)]
    split_ifs with h
    · have : g = n := by omega
      subst this
      have hc : ((g - 1 : ℕ) : ℝ) + 1 = g := by rw [Nat.cast_sub hg]; push_cast; ring
      rw [hc]; have : (0:ℝ) < g := by exact_mod_cast hg
      field_simp; norm_num
    · simp

end SFAux

open ShapleyFair in
theorem solution :
    (∀ {n m : ℕ}, 0 < n → ∀ a : Fin n → Fin m → ℝ,
      (∀ i e, 0 ≤ a i e) → ∀ γ : ℝ, RatioBound a γ →
      Feasible (linearAlgAllocation a) ∧
        IsSVF (linearInstance a) (Real.log γ + 1) (linearAlgAllocation a)) ∧
    (∃ c d : ℕ, ∀ n m : ℕ, linearAlgCost n m ≤ c * (n + m + 1) ^ d) ∧
    (∀ n g : ℕ, 1 ≤ g → g ≤ n →
      let a : Fin n → Fin 1 → ℝ := fun i _ => gammaHardValue g i
      RatioBound a g ∧
        (∃ i j : Fin n, a j 0 ≠ 0 ∧ a i 0 = (g : ℝ) * a j 0) ∧
        ∀ x : Allocation n 1, ∀ α : ℝ,
          Feasible x → IsSVF (gammaHardInstance g n) α x →
            harmonicReal (g - 1) / 2 ≤ α) := by
  refine ⟨?_, SFAux.cost_bound, ?_⟩
  · intro n m hn a ha γ hγ
    apply SFAux.linearAlg_svf hn a ha _ (by linarith [Real.log_nonneg hγ.1])
    exact SFAux.itemRatio_le_gamma hn a ha γ hγ
  · intro n g hg hgn
    refine ⟨SFAux.gamma_ratio n g hg, SFAux.gamma_witness n g hg hgn, fun x α hx hs => ?_⟩
    have hc : ∀ i : Fin n, 0 ≤ gammaHardValue g i := fun i =>
      le_trans zero_le_one (SFAux.ghv_ge_one i)
    exact (SFAux.gamma_lower n g hg hgn).trans
      (SFAux.RT_le_of_svf (fun i : Fin n => gammaHardValue g i) hc x α hx hs)
