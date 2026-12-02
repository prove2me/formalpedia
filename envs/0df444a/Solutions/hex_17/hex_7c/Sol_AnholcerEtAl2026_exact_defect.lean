-- Prove2me | solution 1 for AnholcerEtAl2026.exact_defect
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:29:34.645983+00:00
-- url     : https://prove2.me/submissions/c17e08b4-c879-4331-9ccd-7b25d68c5f39

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Choose

namespace AnholcerEtAl2026

open Finset

variable {n m : ℕ}

lemma best_mem_of_nonempty (σ : Fin n → Equiv.Perm (Fin m)) (a : Fin n)
    {S : Finset (Fin m)} (hS : S.Nonempty) (fallback : Fin m) : best σ a S fallback ∈ S := by
  rw [best, dif_pos hS]
  obtain ⟨g, hg, he⟩ := mem_map.mp (max'_mem (S.map (σ a).toEmbedding) (by simpa using hS))
  rw [← he]
  simpa using hg

lemma rank_le_rank_best (σ : Fin n → Equiv.Perm (Fin m)) (a : Fin n)
    {S : Finset (Fin m)} {g : Fin m} (hg : g ∈ S) (fallback : Fin m) :
    σ a g ≤ σ a (best σ a S fallback) := by
  rw [best, dif_pos ⟨g, hg⟩, Equiv.apply_symm_apply]
  exact le_max' (S.map (σ a).toEmbedding) (σ a g) (mem_map.mpr ⟨g, hg, rfl⟩)

/-- A prescribed permutation of the goods is the greedy run if every picker ranks her assigned
    good above all goods assigned to later turns. -/
lemma taken_eq_of_rank_decreasing (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n)
    (q : Equiv.Perm (Fin m))
    (hr : ∀ s t, s < t → σ (w s) (q t) < σ (w s) (q s)) :
    taken σ w = q := by
  have hbest (s : Fin m) (H : ∀ t : Fin m, q t ∈ rem σ w s ↔ s ≤ t) :
      taken σ w s = q s := by
    have hs : q s ∈ rem σ w s := (H s).2 le_rfl
    let u := q.symm (taken σ w s)
    have hu_eq : q u = taken σ w s := q.apply_symm_apply _
    have hu : s ≤ u := (H u).1 (hu_eq ▸ best_mem_of_nonempty σ (w s) ⟨q s, hs⟩ s)
    have hle := rank_le_rank_best σ (w s) hs s
    change σ (w s) (q s) ≤ σ (w s) (taken σ w s) at hle
    rw [← hu_eq] at hle
    have hus : u = s := le_antisymm (le_of_not_gt fun hlt => (not_lt_of_ge hle) (hr s u hlt)) hu
    rw [← hu_eq, hus]
  have hstep (k : ℕ) : ∀ t : Fin m, q t ∈ rem σ w k ↔ k ≤ (t : ℕ) := by
    induction k with
    | zero => simp [rem]
    | succ k ih =>
      intro t
      by_cases hk : k < m
      · let s : Fin m := ⟨k, hk⟩
        have hb : best σ (w s) (rem σ w k) s = q s := hbest s ih
        have hne : (¬ q t = q s) ↔ (t : ℕ) ≠ k := by
          change q t ≠ q s ↔ (t : ℕ) ≠ k
          rw [q.injective.ne_iff, ← Fin.val_ne_iff]
        rw [rem, dif_pos hk, show (⟨k, hk⟩ : Fin m) = s from rfl, hb,
          mem_sdiff, mem_singleton, ih, hne]
        omega
      · rw [rem, dif_neg hk, ih]
        omega
  funext s
  exact hbest s (hstep s)

/-- Any observer ranking consistent with the observer's own greedy picks is realizable with the
    goods labelled by their turn of selection. -/
lemma exists_profile_taken_id (w : Fin m → Fin n) (i : Fin n) (r : Equiv.Perm (Fin m))
    (hr : ∀ s t, w s = i → s < t → r t < r s) :
    ∃ σ : Fin n → Equiv.Perm (Fin m), σ i = r ∧ taken σ w = id := by
  let σ : Fin n → Equiv.Perm (Fin m) := fun a => if a = i then r else Fin.revPerm
  refine ⟨σ, if_pos rfl, taken_eq_of_rank_decreasing σ w (Equiv.refl _) ?_⟩
  intro s t hst
  by_cases hs : w s = i
  · simpa [σ, hs] using hr s t hs hst
  · simpa [σ, hs, Fin.revPerm] using Fin.rev_lt_rev.mpr hst

lemma card_rem_eq (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) (k : ℕ) :
    (rem σ w k).card = m - k := by
  induction k with
  | zero => simp [rem]
  | succ k ih =>
    by_cases hk : k < m
    · have hn : (rem σ w k).Nonempty := card_pos.mp (by omega)
      rw [rem, dif_pos hk, sdiff_singleton_eq_erase,
        card_erase_of_mem (best_mem_of_nonempty σ _ hn _), ih]
      omega
    · rw [rem, dif_neg hk, ih]
      omega

lemma taken_mem_rem (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) (t : Fin m) :
    taken σ w t ∈ rem σ w t :=
  best_mem_of_nonempty σ _ (card_pos.mp (by rw [card_rem_eq]; exact Nat.sub_pos_of_lt t.isLt)) _

lemma rem_succ_subset (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) (k : ℕ) :
    rem σ w (k + 1) ⊆ rem σ w k := by
  rw [rem]
  split_ifs <;> simp

lemma taken_mem_rem_of_le (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n)
    {s t : Fin m} (hst : s ≤ t) : taken σ w t ∈ rem σ w s :=
  (antitone_nat_of_succ_le (rem_succ_subset σ w) hst) (taken_mem_rem σ w t)

lemma taken_injective (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) :
    Function.Injective (taken σ w) := by
  have hne (s t : Fin m) (hst : s < t) : taken σ w s ≠ taken σ w t := by
    have ht := (antitone_nat_of_succ_le (rem_succ_subset σ w) (show (s : ℕ) + 1 ≤ t from hst))
      (taken_mem_rem σ w t)
    rw [rem, dif_pos s.isLt, mem_sdiff, mem_singleton] at ht
    exact Ne.symm ht.2
  intro s t hst
  rcases lt_trichotomy s t with hs | hs | hs
  · exact (hne s t hs hst).elim
  · exact hs
  · exact (hne t s hs hst.symm).elim

/-- The permutation sending each turn to the good taken on that turn. -/
noncomputable def takenPerm (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) :
    Equiv.Perm (Fin m) :=
  Equiv.ofBijective (taken σ w) (taken_injective σ w).bijective_of_finite

lemma taken_rank_lt (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n)
    {s t : Fin m} (hst : s < t) : σ (w s) (taken σ w t) < σ (w s) (taken σ w s) := by
  refine lt_of_le_of_ne (rank_le_rank_best σ (w s) (taken_mem_rem_of_le σ w hst.le) s) ?_
  exact ((σ (w s)).injective.comp (taken_injective σ w)).ne hst.ne'

/-- The difference between the two counts of turns ranked above `g`. -/
def rankBalance (r : Equiv.Perm (Fin m)) (P S : Finset (Fin m)) (g : Fin m) : ℤ :=
  ((S.filter fun t => r g < r t).card : ℤ) - (P.filter fun t => r g < r t).card

/-- Later target turns outranking `g` can only contribute up to a single feasible cutoff. -/
lemma exists_rankBalance_le_cutoff (r : Equiv.Perm (Fin m)) (P S : Finset (Fin m))
    (hr : ∀ p ∈ P, ∀ t, p < t → r t < r p) (g : Fin m) (hg : g ∉ P) :
    ∃ y ∈ Icc ((g : ℕ) + 1) m, rankBalance r P S g ≤
      ((S.filter fun t : Fin m => (t : ℕ) < y).card : ℤ) - (P.filter fun t : Fin m => (t : ℕ) < y).card := by
  let T := insert g (S.filter fun t => r g < r t)
  have hgT : g ∈ T := mem_insert_self _ _
  let u := T.max' ⟨g, hgT⟩
  have hu : u ∈ T := max'_mem _ _
  have hgu : g ≤ u := le_max' T g hgT
  refine ⟨(u : ℕ) + 1, mem_Icc.mpr ⟨Nat.succ_le_succ hgu, u.isLt⟩, ?_⟩
  have hS : (S.filter fun t => r g < r t) ⊆ S.filter fun t : Fin m => (t : ℕ) < (u : ℕ) + 1 := by
    intro t ht
    have htu : t ≤ u := le_max' T t (mem_insert_of_mem ht)
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, Nat.lt_succ_of_le htu⟩
  have hP : (P.filter fun t : Fin m => (t : ℕ) < (u : ℕ) + 1) ⊆ P.filter fun t => r g < r t := by
    intro p hp
    obtain ⟨hpP, hpu⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hpP, ?_⟩
    by_cases hpg : p < g
    · exact hr p hpP g hpg
    · have hgp : g < p := lt_of_le_of_ne (le_of_not_gt hpg) (fun e => hg (e.symm ▸ hpP))
      have huS : u ∈ S.filter fun t => r g < r t :=
        (mem_insert.mp hu).resolve_left (fun e => by subst u; omega)
      have hru := (mem_filter.mp huS).2
      exact hru.trans_le (le_of_lt_or_eq (by
        rcases (show p ≤ u from Nat.le_of_lt_succ hpu).lt_or_eq with hlt | heq
        · exact Or.inl (hr p hpP u hlt)
        · exact Or.inr (congrArg r heq.symm)))
  unfold rankBalance
  exact sub_le_sub (by exact_mod_cast card_le_card hS) (by exact_mod_cast card_le_card hP)

def prefixCard (S : Finset (Fin m)) (y : ℕ) : ℕ :=
  (S.filter fun t : Fin m => (t : ℕ) < y).card

lemma walk_eq_prefixCard (w : List (Fin n)) (h : ℕ) {i j : Fin n} (hij : i ≠ j) (y : ℕ) :
    walk w h i j y = (prefixCard (turnsOf w j \ lastTurns w h j) y : ℤ) -
      prefixCard (turnsOf w i) y := by
  let A := univ.filter (fun t : Fin w.length => (t : ℕ) < y)
  let R := turnsOf w j \ lastTurns w h j
  let P := turnsOf w i
  have hR : A.filter (· ∈ R) = R.filter (fun t : Fin w.length => (t : ℕ) < y) := by
    ext t
    simp [A, and_comm]
  have hP : A.filter (· ∈ P) = P.filter (fun t : Fin w.length => (t : ℕ) < y) := by
    ext t
    simp [A, and_comm]
  change ∑ t ∈ A, eps w h i j t = (prefixCard R y : ℤ) - prefixCard P y
  calc
    _ = ∑ t ∈ A, ((if t ∈ R then (1 : ℤ) else 0) - (if t ∈ P then 1 else 0)) := by
      apply sum_congr rfl
      intro t _
      by_cases hi : w.get t = i
      · simp only [eps, R, P, mem_sdiff, turnsOf, mem_filter, mem_univ, true_and, hi, hij,
          if_true, if_false, false_and, zero_sub]
      · simp only [eps, R, P, mem_sdiff, turnsOf, mem_filter, mem_univ, true_and, hi,
          if_false, sub_zero]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, ← sum_filter, hR, hP]
      simp [prefixCard]

lemma rankBalance_le_walk_sup (w : List (Fin n)) (h : ℕ) {i j : Fin n} (hij : i ≠ j)
    (r : Equiv.Perm (Fin w.length)) (S : Finset (Fin w.length))
    (hr : ∀ p ∈ turnsOf w i, ∀ t, p < t → r t < r p)
    (hS : ∀ y, prefixCard S y ≤ prefixCard (turnsOf w j \ lastTurns w h j) y)
    (g : Fin w.length) (hg : g ∉ turnsOf w i) :
    rankBalance r (turnsOf w i) S g ≤ walk w h i j ((g : ℕ) + 1) + liftGain w h i j g := by
  obtain ⟨y, hy, hle⟩ := exists_rankBalance_le_cutoff r (turnsOf w i) S hr g hg
  change rankBalance r (turnsOf w i) S g ≤ (prefixCard S y : ℤ) -
    prefixCard (turnsOf w i) y at hle
  unfold liftGain
  have hprefix : (prefixCard S y : ℤ) ≤ prefixCard (turnsOf w j \ lastTurns w h j) y := by
    exact_mod_cast hS y
  have hsup := le_sup' (walk w h i j) hy
  rw [walk_eq_prefixCard w h hij y] at hsup
  omega

/-- An injective linearly ordered key induces a permutation that assigns higher scores to
    earlier keys. -/
lemma exists_ranking_of_key {α : Type*} [LinearOrder α] (key : Fin m → α)
    (hk : Function.Injective key) :
    ∃ r : Equiv.Perm (Fin m), ∀ s t, r t < r s ↔ key s < key t := by
  let lower (s : Fin m) := univ.filter fun t => key s < key t
  let rank (s : Fin m) : Fin m := ⟨(lower s).card, by
    simpa using card_lt_univ_of_notMem (x := s) (s := lower s) (by simp [lower])⟩
  have hrank {s t : Fin m} (hst : key s < key t) : rank t < rank s := by
    change (lower t).card < (lower s).card
    apply card_lt_card
    rw [ssubset_iff_subset_ne]
    refine ⟨?_, fun he => ?_⟩
    · intro u hu
      simp only [lower, mem_filter, mem_univ, true_and] at hu ⊢
      exact hst.trans hu
    · have ht : t ∈ lower s := by simp [lower, hst]
      rw [← he] at ht
      simp [lower] at ht
  have hinj : Function.Injective rank := by
    intro s t hst
    apply hk
    rcases lt_trichotomy (key s) (key t) with h | h | h
    · exact ((hrank h).ne hst.symm).elim
    · exact h
    · exact ((hrank h).ne hst).elim
  refine ⟨Equiv.ofBijective rank hinj.bijective_of_finite, fun s t => ⟨fun h => ?_, hrank⟩⟩
  change rank t < rank s at h
  rcases lt_trichotomy (key s) (key t) with hst | hst | hst
  · exact hst
  · exact (h.ne (congrArg rank (hk hst)).symm).elim
  · exact (h.asymm (hrank hst)).elim

/-- Keep the turns of `A` chronological, inserting the other turns immediately after the
    specified cuts. Ties between inserted turns are resolved chronologically. -/
lemma exists_ranking_at_cutoffs (A : Finset (Fin m)) (cut : Fin m → ℕ)
    (hc : ∀ g ∉ A, (g : ℕ) + 1 ≤ cut g) :
    ∃ r : Equiv.Perm (Fin m),
      (∀ p ∈ A, ∀ t, p < t → r t < r p) ∧
      (∀ s ∈ A, ∀ t ∈ A, r t < r s ↔ s < t) ∧
      (∀ s ∈ A, ∀ g ∉ A, r g < r s ↔ (s : ℕ) < cut g) := by
  let key (t : Fin m) : ℕ ×ₗ Fin m :=
    toLex (if t ∈ A then 2 * ((t : ℕ) + 1) else 2 * cut t + 1, t)
  have hk : Function.Injective key := fun _ _ he => congrArg (fun k => (ofLex k).2) he
  obtain ⟨r, hr⟩ := exists_ranking_of_key key hk
  have hA (s t : Fin m) (hs : s ∈ A) (ht : t ∈ A) : r t < r s ↔ s < t := by
    rw [hr, Prod.Lex.lt_iff]
    simp only [key, ofLex_toLex, if_pos hs, if_pos ht]
    change (2 * ((s : ℕ) + 1) < 2 * ((t : ℕ) + 1) ∨
      2 * ((s : ℕ) + 1) = 2 * ((t : ℕ) + 1) ∧ (s : ℕ) < (t : ℕ)) ↔ (s : ℕ) < (t : ℕ)
    omega
  have hG (s g : Fin m) (hs : s ∈ A) (hg : g ∉ A) : r g < r s ↔ (s : ℕ) < cut g := by
    rw [hr, Prod.Lex.lt_iff]
    simp only [key, ofLex_toLex, if_pos hs, if_neg hg]
    omega
  refine ⟨r, ?_, fun s hs t ht => hA s t hs ht, fun s hs g hg => hG s g hs hg⟩
  intro p hp t hpt
  by_cases ht : t ∈ A
  · exact (hA p t hp ht).2 hpt
  · exact (hG p t hp ht).2 ((show (p : ℕ) < (t : ℕ) from hpt).trans_le (Nat.le_of_succ_le (hc t ht)))

lemma retained_card (w : List (Fin n)) (h : ℕ) (j : Fin n) :
    (turnsOf w j \ lastTurns w h j).card = (turnsOf w j).card - min h (turnsOf w j).card := by
  let Q := turnsOf w j
  let e : Fin Q.card ↪o Fin w.length := Q.orderEmbOfFin rfl
  have he : univ.map e.toEmbedding = Q := map_orderEmbOfFin_univ _ _
  have hLater (r : Fin Q.card) : (Q.filter fun s => e r < s).card = Q.card - 1 - (r : ℕ) := by
    calc
      _ = ((univ.map e.toEmbedding).filter fun s => e r < s).card := by rw [he]
      _ = (Ioi r).card := by
        rw [filter_map, card_map]
        congr 1
        ext s
        simp
      _ = _ := Fin.card_Ioi r
  have hfilter : Q \ lastTurns w h j = (univ.filter fun r : Fin Q.card => (r : ℕ) <
      Q.card - min h Q.card).map e.toEmbedding := by
    ext t
    by_cases ht : t ∈ Q
    · have ht' : t ∈ univ.map e.toEmbedding := by rw [he]; exact ht
      obtain ⟨r, _, hr⟩ := mem_map.mp ht'
      subst t
      change e r ∈ Q at ht
      change e r ∈ Q \ Q.filter (fun t => (Q.filter fun s => t < s).card < h) ↔ e r ∈ _
      rw [mem_sdiff, mem_filter, hLater]
      have hmap : e r ∈ (univ.filter fun s : Fin Q.card => (s : ℕ) < Q.card - min h Q.card).map
          e.toEmbedding ↔ (r : ℕ) < Q.card - min h Q.card := by
        change e.toEmbedding r ∈ _ ↔ _
        simp
      simp only [hmap, ht, true_and]
      have hrlt := r.isLt
      omega
    · constructor
      · exact fun hs => (ht (mem_sdiff.mp hs).1).elim
      · intro hs
        exfalso
        apply ht
        rw [← he]
        exact map_subset_map.mpr (filter_subset _ _) hs
  change (Q \ lastTurns w h j).card = Q.card - min h Q.card
  rw [hfilter, card_map, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le _ _)]

lemma retained_lt_last (w : List (Fin n)) (h : ℕ) (j : Fin n) {s t : Fin w.length}
    (hs : s ∈ turnsOf w j \ lastTurns w h j) (ht : t ∈ lastTurns w h j) : s < t := by
  obtain ⟨hsQ, hsD⟩ := mem_sdiff.mp hs
  unfold lastTurns at hsD ht
  have htcount := (mem_filter.mp ht).2
  have hscount : h ≤ ((turnsOf w j).filter (fun u => s < u)).card := by
    exact Nat.le_of_not_gt (fun hl => hsD (mem_filter.mpr ⟨hsQ, hl⟩))
  by_contra! hts
  have hsub : ((turnsOf w j).filter fun u => s < u) ⊆ (turnsOf w j).filter (fun u => t < u) := by
    intro u hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1, hts.trans_lt (mem_filter.mp hu).2⟩
  exact (not_lt_of_ge (hscount.trans (card_le_card hsub))) htcount

lemma prefixCard_le_retained (w : List (Fin n)) (h : ℕ) (j : Fin n) (S : Finset (Fin w.length))
    (hS : S ⊆ turnsOf w j) (hc : S.card = (turnsOf w j).card - min h (turnsOf w j).card)
    (y : ℕ) : prefixCard S y ≤ prefixCard (turnsOf w j \ lastTurns w h j) y := by
  let R := turnsOf w j \ lastTurns w h j
  by_cases hy : ∀ t ∈ R, (t : ℕ) < y
  · rw [prefixCard, prefixCard, filter_true_of_mem hy, retained_card, ← hc]
    exact card_le_card (filter_subset _ _)
  · push Not at hy
    obtain ⟨t, ht, hty⟩ := hy
    apply card_le_card
    intro s hs
    obtain ⟨hsS, hsy⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hS hsS, fun hsD => ?_⟩, hsy⟩
    exact (not_lt_of_ge (show s ≤ t from hsy.le.trans hty)) (retained_lt_last w h j ht hsD)

private def rankSum (r : Equiv.Perm (Fin m)) (S : Finset (Fin m)) : ℤ :=
  ∑ t ∈ S, (((r t : ℕ) : ℤ) + 1)

private lemma sum_rank_filter_eq (r : Equiv.Perm (Fin m)) (S T : Finset (Fin m)) :
    (∑ g ∈ T, ((S.filter fun t => r g < r t).card : ℤ)) =
      ∑ t ∈ S, ((T.filter fun g => r g < r t).card : ℤ) := by
  simp only [← sum_boole (R := ℤ)]
  exact sum_comm

private lemma rankSum_eq (r : Equiv.Perm (Fin m)) (S : Finset (Fin m)) :
    rankSum r S = (S.card : ℤ) + ∑ g : Fin m, ((S.filter fun t => r g < r t).card : ℤ) := by
  rw [sum_rank_filter_eq]
  have hc (t : Fin m) : (univ.filter fun g => r g < r t).card = (r t : ℕ) := by
    rw [← Fin.card_Iio (r t)]
    exact card_equiv r (by simp)
  simp [rankSum, hc, sum_add_distrib, add_comm]

private lemma rankSum_sub_eq (r : Equiv.Perm (Fin m)) (P S : Finset (Fin m)) :
    rankSum r S - rankSum r P = (S.card : ℤ) - P.card + ∑ g : Fin m, rankBalance r P S g := by
  simp only [rankSum_eq, rankBalance, sum_sub_distrib]
  omega

private lemma sum_self_rank_filter (r : Equiv.Perm (Fin m)) (S : Finset (Fin m)) :
    (∑ g ∈ S, ((S.filter fun t => r g < r t).card : ℤ)) = (S.card.choose 2 : ℤ) := by
  let T := S.map r.toEmbedding
  have hpair : ((S ×ˢ S).filter (fun p => r p.1 < r p.2)).card = S.card.choose 2 := by
    calc
      _ = ((T ×ˢ T).filter (fun p => p.1 < p.2)).card := by
        apply card_equiv (Equiv.prodCongr r r)
        intro p
        rcases p with ⟨s, t⟩
        simp [T]
      _ = _ := by rw [card_product_filter_lt, card_map]
  rw [← hpair, ← sum_boole (R := ℤ), sum_product]
  exact sum_congr rfl fun g _ => (sum_boole (fun t => r g < r t) S).symm

private lemma rev_lt_rev_iff (s t : Fin m) : Fin.revPerm t < Fin.revPerm s ↔ s < t :=
  Fin.rev_lt_rev

private lemma rankBalance_rev_eq (P S : Finset (Fin m)) (g : Fin m) :
    rankBalance Fin.revPerm P S g = (prefixCard S (g : ℕ) : ℤ) - prefixCard P (g : ℕ) := by
  simp only [rankBalance, prefixCard, rev_lt_rev_iff]
  rfl

private lemma rankSum_rev_eq (w : List (Fin n)) (S : Finset (Fin w.length)) :
    rankSum Fin.revPerm S = (∑ t ∈ S, cval w t : ℕ) := by
  rw [rankSum, Nat.cast_sum]
  apply sum_congr rfl
  intro t _
  have ht := t.isLt
  change ((w.length - ((t : ℕ) + 1) : ℕ) : ℤ) + 1 = (w.length - (t : ℕ) : ℕ)
  omega

private lemma sum_target_rank_filter_le (r : Equiv.Perm (Fin m)) {S R Q : Finset (Fin m)}
    (hS : S ⊆ Q) (hR : R ⊆ Q) (hc : S.card = R.card)
    (horder : ∀ s ∈ R, ∀ t ∈ Q \ R, s < t) :
    (∑ g ∈ Q, ((S.filter fun t => r g < r t).card : ℤ)) ≤
      ∑ g ∈ Q, ((R.filter fun t => Fin.revPerm g < Fin.revPerm t).card : ℤ) := by
  have hsplit (a : Equiv.Perm (Fin m)) {U : Finset (Fin m)} (hU : U ⊆ Q) :
      (∑ g ∈ Q, ((U.filter fun t => a g < a t).card : ℤ)) =
        (∑ g ∈ Q \ U, ((U.filter fun t => a g < a t).card : ℤ)) + (U.card.choose 2 : ℤ) := by
    rw [← sum_self_rank_filter a U, sum_sdiff hU]
  have hcomp : (Q \ S).card = (Q \ R).card := by rw [card_sdiff_of_subset hS, card_sdiff_of_subset hR, hc]
  rw [hsplit r hS, hsplit Fin.revPerm hR, hc]
  apply add_le_add_left
  calc
    _ ≤ ∑ _g ∈ Q \ S, (S.card : ℤ) := by
      apply sum_le_sum
      intro g _
      exact_mod_cast card_le_card (filter_subset (fun t => r g < r t) S)
    _ = ∑ _g ∈ Q \ R, (R.card : ℤ) := by simp [hcomp, hc]
    _ = _ := by
      apply sum_congr rfl
      intro g hg
      rw [filter_true_of_mem (fun t ht => (rev_lt_rev_iff t g).2 (horder t ht g hg))]

private lemma prefixCard_succ_of_notMem (S : Finset (Fin m)) (g : Fin m) (hg : g ∉ S) :
    prefixCard S ((g : ℕ) + 1) = prefixCard S (g : ℕ) := by
  unfold prefixCard
  congr 1
  ext t
  simp only [mem_filter]
  refine and_congr_right fun ht => ?_
  have hne : (t : ℕ) ≠ (g : ℕ) := fun he => hg ((Fin.ext he) ▸ ht)
  omega

private lemma rankBalance_le_on_own (r : Equiv.Perm (Fin m)) (P S R : Finset (Fin m))
    (hr : ∀ p ∈ P, ∀ t, p < t → r t < r p) (hprefix : ∀ y, prefixCard S y ≤ prefixCard R y)
    (p : Fin m) (hp : p ∈ P) : rankBalance r P S p ≤ rankBalance Fin.revPerm P R p := by
  have hS : S.filter (fun t => r p < r t) ⊆ S.filter (fun t : Fin m => (t : ℕ) < p) := by
    intro t ht
    obtain ⟨htS, hrt⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨htS, ?_⟩
    rcases lt_trichotomy t p with h | rfl | h
    · exact h
    · exact (lt_irrefl _ hrt).elim
    · exact (hrt.asymm (hr p hp t h)).elim
  have hP : P.filter (fun t : Fin m => (t : ℕ) < p) ⊆ P.filter (fun t => r p < r t) := by
    intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, hr t (mem_filter.mp ht).1 p (mem_filter.mp ht).2⟩
  have hSc : ((S.filter fun t => r p < r t).card : ℤ) ≤ prefixCard R p := by
    exact_mod_cast (card_le_card hS).trans (hprefix p)
  rw [rankBalance_rev_eq, rankBalance]
  exact sub_le_sub hSc (by exact_mod_cast card_le_card hP)

private lemma sum_rankBalance_le_on_target (r : Equiv.Perm (Fin m)) (P Q S R : Finset (Fin m))
    (hr : ∀ p ∈ P, ∀ t, p < t → r t < r p) (hS : S ⊆ Q) (hR : R ⊆ Q)
    (hc : S.card = R.card) (horder : ∀ s ∈ R, ∀ t ∈ Q \ R, s < t) :
    (∑ g ∈ Q, rankBalance r P S g) ≤ ∑ g ∈ Q, rankBalance Fin.revPerm P R g := by
  simp only [rankBalance, sum_sub_distrib]
  apply sub_le_sub (sum_target_rank_filter_le r hS hR hc horder)
  apply sum_le_sum
  intro g _
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨htP, htg⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨htP, hr t htP g ((rev_lt_rev_iff t g).1 htg)⟩

private def thirdTurns (w : List (Fin n)) (i j : Fin n) : Finset (Fin w.length) :=
  univ \ (turnsOf w i ∪ turnsOf w j)

private lemma thirdTurns_eq_filter (w : List (Fin n)) (i j : Fin n) :
    thirdTurns w i j = univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j) := by
  ext t
  simp [thirdTurns, turnsOf, not_or]

private lemma turnsOf_disjoint (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (turnsOf w i) (turnsOf w j) := by
  rw [disjoint_left]
  intro t hi hj
  have hmem {a : Fin n} (ha : t ∈ turnsOf w a) : w.get t = a := (mem_filter.mp ha).2
  exact hij ((hmem hi).symm.trans (hmem hj))

private lemma sum_turn_partition {α : Type*} [AddCommMonoid α]
    (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j) (f : Fin w.length → α) :
    (∑ t, f t) = (∑ t ∈ thirdTurns w i j, f t) +
      ((∑ t ∈ turnsOf w i, f t) + ∑ t ∈ turnsOf w j, f t) := by
  rw [← sum_union (turnsOf_disjoint w hij), thirdTurns, sum_sdiff (subset_univ _)]

private lemma rankBalance_rev_eq_walk_succ (w : List (Fin n)) (h : ℕ) {i j : Fin n}
    (hij : i ≠ j) (g : Fin w.length) (hg : g ∈ thirdTurns w i j) :
    rankBalance Fin.revPerm (turnsOf w i) (turnsOf w j \ lastTurns w h j) g =
      walk w h i j ((g : ℕ) + 1) := by
  have hgA : g ∉ turnsOf w i ∪ turnsOf w j := (mem_sdiff.mp hg).2
  rw [rankBalance_rev_eq, walk_eq_prefixCard w h hij,
    prefixCard_succ_of_notMem _ g (fun hR => hgA (mem_union_right _ (mem_sdiff.mp hR).1)),
    prefixCard_succ_of_notMem _ g (fun hP => hgA (mem_union_left _ hP))]

private lemma rankSum_sub_le_chrono_add_lam (w : List (Fin n)) (h : ℕ) {i j : Fin n}
    (hij : i ≠ j) (r : Equiv.Perm (Fin w.length)) (S : Finset (Fin w.length))
    (hr : ∀ p ∈ turnsOf w i, ∀ t, p < t → r t < r p)
    (hS : S ⊆ turnsOf w j) (hc : S.card = (turnsOf w j).card - min h (turnsOf w j).card) :
    rankSum r S - rankSum r (turnsOf w i) ≤
      rankSum Fin.revPerm (turnsOf w j \ lastTurns w h j) - rankSum Fin.revPerm (turnsOf w i) +
        Lam w h i j := by
  let P := turnsOf w i
  let Q := turnsOf w j
  let R := Q \ lastTurns w h j
  have hcard : S.card = R.card := hc.trans (retained_card w h j).symm
  have hprefix := prefixCard_le_retained w h j S hS hc
  have hown : (∑ p ∈ P, rankBalance r P S p) ≤ ∑ p ∈ P, rankBalance Fin.revPerm P R p :=
    sum_le_sum (fun p hp => rankBalance_le_on_own r P S R hr hprefix p hp)
  have htarget := sum_rankBalance_le_on_target r P Q S R hr hS sdiff_subset hcard (by
    intro s hs t ht
    apply retained_lt_last w h j hs
    exact not_not.mp fun h => (mem_sdiff.mp ht).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1, h⟩))
  have hthird : (∑ g ∈ thirdTurns w i j, rankBalance r P S g) ≤
      (∑ g ∈ thirdTurns w i j, rankBalance Fin.revPerm P R g) + Lam w h i j := by
    rw [Lam, ← thirdTurns_eq_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro g hg
    rw [rankBalance_rev_eq_walk_succ w h hij g hg]
    have hgP : g ∉ P := fun hp => (mem_sdiff.mp hg).2 (mem_union_left _ hp)
    exact rankBalance_le_walk_sup w h hij r S hr hprefix g hgP
  change rankSum r S - rankSum r P ≤ rankSum Fin.revPerm R - rankSum Fin.revPerm P + Lam w h i j
  rw [rankSum_sub_eq, rankSum_sub_eq, hcard, sum_turn_partition w hij, sum_turn_partition w hij]
  dsimp only [P, Q] at hown htarget hthird ⊢
  omega

private lemma chrono_defect_eq (w : List (Fin n)) (h : ℕ) (i j : Fin n) :
    rankSum Fin.revPerm (turnsOf w j \ lastTurns w h j) - rankSum Fin.revPerm (turnsOf w i) =
      (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) := by
  rw [rankSum_rev_eq, rankSum_rev_eq, F, F]
  have hsub : lastTurns w h j ⊆ turnsOf w j := filter_subset _ _
  have hs := sum_sdiff hsub (f := cval w)
  omega

private lemma exists_rankSum_sub_eq_chrono_add_lam (w : List (Fin n)) (h : ℕ) {i j : Fin n}
    (hij : i ≠ j) : ∃ r : Equiv.Perm (Fin w.length),
      (∀ p ∈ turnsOf w i, ∀ t, p < t → r t < r p) ∧
      rankSum r (turnsOf w j \ lastTurns w h j) - rankSum r (turnsOf w i) =
        rankSum Fin.revPerm (turnsOf w j \ lastTurns w h j) - rankSum Fin.revPerm (turnsOf w i) +
          Lam w h i j := by
  classical
  let P := turnsOf w i
  let Q := turnsOf w j
  let R := Q \ lastTurns w h j
  let A := P ∪ Q
  choose cut hcut hwalk using fun g : Fin w.length =>
    exists_mem_eq_sup' (nonempty_Icc.mpr g.isLt) (walk w h i j)
  obtain ⟨r, hr, hA, hG⟩ := exists_ranking_at_cutoffs A cut
    (fun g _ => (mem_Icc.mp (hcut g)).1)
  refine ⟨r, fun p hp t hpt => hr p (mem_union_left _ hp) t hpt, ?_⟩
  have hP : P ⊆ A := subset_union_left
  have hR : R ⊆ A := sdiff_subset.trans subset_union_right
  have hAt (g : Fin w.length) (hg : g ∈ A) : rankBalance r P R g = rankBalance Fin.revPerm P R g := by
    have hfilter (U : Finset (Fin w.length)) (hU : U ⊆ A) :
        U.filter (fun t => r g < r t) = U.filter (fun t => Fin.revPerm g < Fin.revPerm t) := by
      ext t
      simp only [mem_filter, rev_lt_rev_iff]
      exact and_congr_right fun ht => hA t (hU ht) g hg
    unfold rankBalance
    rw [hfilter R hR, hfilter P hP]
  have hthird (g : Fin w.length) (hg : g ∈ thirdTurns w i j) :
      rankBalance r P R g = rankBalance Fin.revPerm P R g + liftGain w h i j g := by
    have hgA : g ∉ A := (mem_sdiff.mp hg).2
    have hfilter (U : Finset (Fin w.length)) (hU : U ⊆ A) :
        U.filter (fun t => r g < r t) = U.filter (fun t : Fin w.length => (t : ℕ) < cut g) := by
      ext t
      simp only [mem_filter]
      exact and_congr_right fun ht => hG t (hU ht) g hgA
    calc
      _ = walk w h i j (cut g) := by
        rw [rankBalance, hfilter R hR, hfilter P hP, walk_eq_prefixCard w h hij]
        rfl
      _ = _ := by
        rw [rankBalance_rev_eq_walk_succ w h hij g hg, liftGain, hwalk g]
        omega
  have hsum (f : Fin w.length → ℤ) : (∑ t, f t) =
      (∑ t ∈ thirdTurns w i j, f t) + ∑ t ∈ A, f t := by
    rw [thirdTurns, sum_sdiff (show A ⊆ univ from subset_univ _)]
  have hsumA : (∑ t ∈ A, rankBalance r P R t) = ∑ t ∈ A, rankBalance Fin.revPerm P R t :=
    sum_congr rfl hAt
  have hsumThird : (∑ t ∈ thirdTurns w i j, rankBalance r P R t) =
      ∑ t ∈ thirdTurns w i j, (rankBalance Fin.revPerm P R t + liftGain w h i j t) :=
    sum_congr rfl hthird
  change rankSum r R - rankSum r P = rankSum Fin.revPerm R - rankSum Fin.revPerm P + Lam w h i j
  rw [rankSum_sub_eq, rankSum_sub_eq, hsum (rankBalance r P R), hsum (rankBalance Fin.revPerm P R),
    hsumA, hsumThird, sum_add_distrib, Lam, ← thirdTurns_eq_filter]
  omega

private lemma bundle_eq_map_taken (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length))
    (a : Fin n) : bundle σ (turnFn w) a = (turnsOf w a).map (takenPerm σ (turnFn w)).toEmbedding := by
  rw [bundle, map_eq_image]
  rfl

private lemma worth_map_eq_rankSum (σ : Fin n → Equiv.Perm (Fin m)) (i : Fin n)
    (q : Equiv.Perm (Fin m)) (S : Finset (Fin m)) :
    (worth σ i (S.map q.toEmbedding) : ℤ) = rankSum (q.trans (σ i)) S := by
  simp [worth, rankSum, Nat.cast_sum, sum_map, val]

private lemma efhxDefect_le_chrono_add_lam (w : List (Fin n)) (h : ℕ) {i j : Fin n}
    (hij : i ≠ j) (σ : Fin n → Equiv.Perm (Fin w.length)) :
    efhxDefect w σ h i j ≤
      rankSum Fin.revPerm (turnsOf w j \ lastTurns w h j) - rankSum Fin.revPerm (turnsOf w i) +
        Lam w h i j := by
  let q := takenPerm σ (turnFn w)
  let r := q.trans (σ i)
  have hr (p : Fin w.length) (hp : p ∈ turnsOf w i) (t : Fin w.length) (hpt : p < t) :
      r t < r p := by
    have hp' : turnFn w p = i := (mem_filter.mp hp).2
    change σ i (taken σ (turnFn w) t) < σ i (taken σ (turnFn w) p)
    simpa only [hp'] using taken_rank_lt σ (turnFn w) hpt
  unfold efhxDefect
  apply sub_le_iff_le_add.mpr
  apply sup'_le
  intro T hT
  obtain ⟨hT, hc⟩ := mem_powersetCard.mp hT
  let S := T.map q.symm.toEmbedding
  have hmap : S.map q.toEmbedding = T := by
    ext t
    simp [S]
  have hS : S ⊆ turnsOf w j := by
    have he := bundle_eq_map_taken w σ j
    change bundle σ (turnFn w) j = (turnsOf w j).map q.toEmbedding at he
    apply (map_subset_map (f := q.toEmbedding)).mp
    rw [hmap, ← he]
    exact hT
  have hcS : S.card = (turnsOf w j).card - min h (turnsOf w j).card := by
    rw [show S.card = T.card from card_map q.symm.toEmbedding, hc, bundle_eq_map_taken, card_map]
  apply sub_le_iff_le_add.mp
  rw [← hmap, bundle_eq_map_taken w σ i, worth_map_eq_rankSum, worth_map_eq_rankSum]
  exact rankSum_sub_le_chrono_add_lam w h hij r S hr hS hcS

private lemma chrono_add_lam_le_maxDefect (w : List (Fin n)) (h : ℕ) {i j : Fin n}
    (hij : i ≠ j) :
    rankSum Fin.revPerm (turnsOf w j \ lastTurns w h j) - rankSum Fin.revPerm (turnsOf w i) +
        Lam w h i j ≤ maxDefect w h i j := by
  obtain ⟨r, hr, heq⟩ := exists_rankSum_sub_eq_chrono_add_lam w h hij
  obtain ⟨σ, hσ, hrun⟩ := exists_profile_taken_id (turnFn w) i r
    (fun p t hp hpt => hr p (mem_filter.mpr ⟨mem_univ _, hp⟩) t hpt)
  have hbundle (a : Fin n) : bundle σ (turnFn w) a = turnsOf w a := by
    change (turnsOf w a).image (taken σ (turnFn w)) = turnsOf w a
    rw [hrun, image_id]
  have hworth (S : Finset (Fin w.length)) : (worth σ i S : ℤ) = rankSum r S := by
    simp [worth, rankSum, val, hσ, Nat.cast_sum]
  have hmem : turnsOf w j \ lastTurns w h j ∈ (bundle σ (turnFn w) j).powersetCard
      ((bundle σ (turnFn w) j).card - min h (bundle σ (turnFn w) j).card) := by
    rw [hbundle, mem_powersetCard]
    exact ⟨sdiff_subset, retained_card w h j⟩
  rw [← heq]
  calc
    _ ≤ efhxDefect w σ h i j := by
      rw [efhxDefect, hbundle i, ← hworth, ← hworth]
      exact sub_le_sub_right (le_sup' (fun S => (worth σ i S : ℤ)) hmem) _
    _ ≤ maxDefect w h i j := by
      unfold maxDefect
      exact le_sup' (fun σ' => efhxDefect w σ' h i j) (mem_univ σ)

theorem _root_.solution {n : ℕ} (w : List (Fin n)) (i j : Fin n) (hij : i ≠ j)
    (hX : (turnsOf w j).Nonempty) (h : ℕ) :
    maxDefect w h i j =
      (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) + Lam w h i j := by
  have _ := hX
  rw [← chrono_defect_eq]
  apply le_antisymm _ (chrono_add_lam_le_maxDefect w h hij)
  exact sup'_le _ _ (fun σ _ => efhxDefect_le_chrono_add_lam w h hij σ)

end AnholcerEtAl2026
