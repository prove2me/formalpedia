-- Prove2me | solution 1 for AnholcerEtAl2026.forbidden_lengths
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:59:13.635272+00:00
-- url     : https://prove2.me/submissions/f8750109-b1cd-4e7f-a643-6c5af4d9502a

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

namespace AnholcerEtAl2026

open Finset

variable {n m : ℕ}

private lemma best_mem_of_nonempty (σ : Fin n → Equiv.Perm (Fin m)) (a : Fin n)
    {S : Finset (Fin m)} (hS : S.Nonempty) (fallback : Fin m) : best σ a S fallback ∈ S := by
  rw [best, dif_pos hS]
  obtain ⟨g, hg, he⟩ := mem_map.mp (max'_mem (S.map (σ a).toEmbedding) (by simpa using hS))
  rw [← he]
  simpa using hg

private lemma rank_le_rank_best (σ : Fin n → Equiv.Perm (Fin m)) (a : Fin n)
    {S : Finset (Fin m)} {g : Fin m} (hg : g ∈ S) (fallback : Fin m) :
    σ a g ≤ σ a (best σ a S fallback) := by
  rw [best, dif_pos ⟨g, hg⟩, Equiv.apply_symm_apply]
  exact le_max' (S.map (σ a).toEmbedding) (σ a g) (mem_map.mpr ⟨g, hg, rfl⟩)

/-- A prescribed permutation of the goods is the greedy run if every picker ranks her assigned
    good above all goods assigned to later turns. -/
private lemma taken_eq_of_rank_decreasing (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n)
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
private lemma exists_profile_taken_id (w : Fin m → Fin n) (i : Fin n) (r : Equiv.Perm (Fin m))
    (hr : ∀ s t, w s = i → s < t → r t < r s) :
    ∃ σ : Fin n → Equiv.Perm (Fin m), σ i = r ∧ taken σ w = id := by
  let σ : Fin n → Equiv.Perm (Fin m) := fun a => if a = i then r else Fin.revPerm
  refine ⟨σ, if_pos rfl, taken_eq_of_rank_decreasing σ w (Equiv.refl _) ?_⟩
  intro s t hst
  by_cases hs : w s = i
  · simpa [σ, hs] using hr s t hs hst
  · simpa [σ, hs, Fin.revPerm] using Fin.rev_lt_rev.mpr hst

/-- An injective linearly ordered key induces a permutation that assigns higher scores to
    earlier keys. -/
private lemma exists_ranking_of_key {α : Type*} [LinearOrder α] (key : Fin m → α)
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

private lemma card_turnsOf_eq_count (w : List (Fin n)) (a : Fin n) :
    (turnsOf w a).card = w.count a := by
  have h := (List.nodup_finRange w.length).card_eq_countP (P := fun t => w.get t = a)
  rw [List.toFinset_finRange] at h
  have hm : (List.finRange w.length).map w.get = w := by
    simp [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  rw [turnsOf, h]
  calc
    _ = ((List.finRange w.length).map w.get).count a := by
      rw [List.count_eq_countP, List.countP_map]
      simp only [Function.comp_def, Bool.beq_eq_decide_eq]
    _ = _ := congrArg (List.count a) hm

private lemma sum_counts_eq_length (w : List (Fin n)) : (∑ a, w.count a) = w.length := by
  simp_rw [← card_turnsOf_eq_count, turnsOf]
  simpa using sum_card_fiberwise_eq_card_filter univ univ w.get

private lemma val_add_card_higher (r : Equiv.Perm (Fin m)) (t : Fin m) :
    (r t : ℕ) + 1 + (univ.filter fun u => r t < r u).card = m := by
  have hcard : (univ.filter fun u => r t < r u).card = (Ioi (r t)).card :=
    card_equiv r (by simp)
  rw [hcard, Fin.card_Ioi]
  have ht := (r t).isLt
  omega

private lemma two_mul_choose_two (k : ℕ) : 2 * (k.choose 2 : ℤ) = k * ((k : ℤ) - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have h : 2 * (Nat.choose (k + 1) 2 : ℤ) = ((k : ℤ) + 1) * k := by
      exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq k 1).symm :
        2 * Nat.choose (k + 1) 2 = (k + 1) * k)
    simpa using h

/-- If `j` has more than `p + d` turns, universality bounds `2 * d * w.length`,
where `p` is the number of turns of `i`. -/
theorem count_gap (w : List (Fin n)) (hw : Universal ⊤ w) (i j : Fin n) (d : ℕ)
    (hgap : (turnsOf w i).card + d < (turnsOf w j).card) :
    let p := (turnsOf w i).card
    2 * d * w.length ≤ 2 * p ^ 2 + 4 * p * d + d * (d - 1) := by
  classical
  let P := turnsOf w i
  let Q := turnsOf w j
  let p := P.card
  let τ := p + d
  change τ < Q.card at hgap
  change 2 * d * w.length ≤ 2 * p ^ 2 + 4 * p * d + d * (d - 1)
  have hij : i ≠ j := by
    rintro rfl
    change Q.card + d < Q.card at hgap
    omega
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hgap.le
  obtain ⟨g, hg⟩ := card_pos.mp (show 0 < (Q \ T).card by
    rw [card_sdiff_of_subset hT, hTc]
    omega)
  let A := P ∪ T
  let key (t : Fin w.length) : ℕ ×ₗ Fin w.length := toLex (if t ∈ A then 0 else 1, t)
  obtain ⟨r, hr⟩ := exists_ranking_of_key key
    (fun _ _ h => congrArg (fun k => (ofLex k).2) h)
  have hfirst (s t : Fin w.length) (hs : s ∈ A) (ht : t ∉ A) : r t < r s := by
    rw [hr, Prod.Lex.lt_iff]
    simp [key, hs, ht]
  obtain ⟨σ, hσ, hrun⟩ := exists_profile_taken_id (turnFn w) i r (by
    intro s t hs hst
    have hsA : s ∈ A := mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hs⟩)
    by_cases ht : t ∈ A
    · rw [hr, Prod.Lex.lt_iff]
      simp [key, hsA, ht, hst]
    · exact hfirst s t hsA ht)
  have hbundle (a : Fin n) : bundle σ (turnFn w) a = turnsOf w a := by
    change (turnsOf w a).image (taken σ (turnFn w)) = turnsOf w a
    rw [hrun, image_id]
  have hfair := hw σ i j ((SimpleGraph.top_adj i j).2 hij)
  unfold EFXArc at hfair
  rw [hbundle i, hbundle j] at hfair
  have hworth : worth σ i T ≤ worth σ i P := by
    apply le_trans _ (hfair g (mem_sdiff.mp hg).1)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro t ht
    exact mem_sdiff.mpr ⟨hT ht, by
      rintro htg
      exact (mem_sdiff.mp hg).2 ((mem_singleton.mp htg) ▸ ht)⟩
  have hval (t : Fin w.length) :
      (val σ i t : ℤ) + ((univ.filter fun u => r t < r u).card : ℤ) = w.length := by
    rw [val, hσ]
    exact_mod_cast val_add_card_higher r t
  have hown (s : Fin w.length) :
      (val σ i s : ℤ) ≤ w.length - ((P.filter fun u => r s < r u).card : ℤ) := by
    have hc : (P.filter fun u => r s < r u).card ≤ (univ.filter fun u => r s < r u).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    have hc' := (show ((P.filter fun u => r s < r u).card : ℤ) ≤
      (univ.filter fun u => r s < r u).card by exact_mod_cast hc)
    linarith [hval s]
  have htarget (t : Fin w.length) (ht : t ∈ T) :
      (w.length : ℤ) - p - ((T.filter fun u => r t < r u).card : ℤ) ≤ val σ i t := by
    have hc : (univ.filter fun u => r t < r u).card ≤
        p + (T.filter fun u => r t < r u).card := by
      refine (card_le_card ?_).trans (card_union_le P (T.filter fun u => r t < r u))
      intro u hu
      have hru := (mem_filter.mp hu).2
      have huA : u ∈ A := by
        by_contra hnot
        exact hru.asymm (hfirst t u (mem_union_right _ ht) hnot)
      exact (mem_union.mp huA).elim (mem_union_left _) (fun huT =>
        mem_union_right _ (mem_filter.mpr ⟨huT, hru⟩))
    have hc' : ((univ.filter fun u => r t < r u).card : ℤ) ≤
        p + ((T.filter fun u => r t < r u).card : ℤ) := by exact_mod_cast hc
    linarith [hval t]
  have hownSum : (worth σ i P : ℤ) ≤ (p : ℤ) * w.length - (p.choose 2 : ℤ) := by
    unfold worth
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ s ∈ P, ((w.length : ℤ) - ((P.filter fun u => r s < r u).card : ℤ)) :=
        sum_le_sum (fun s _ => hown s)
      _ = _ := by rw [sum_sub_distrib, sum_self_rank_filter]; simp [p, mul_comm]
  have htargetSum : (τ : ℤ) * ((w.length : ℤ) - p) - (τ.choose 2 : ℤ) ≤ worth σ i T := by
    unfold worth
    rw [Nat.cast_sum]
    calc
      _ = ∑ t ∈ T, ((w.length : ℤ) - p - ((T.filter fun u => r t < r u).card : ℤ)) := by
        simp only [sum_sub_distrib, sum_self_rank_filter, sum_const, nsmul_eq_mul, hTc, mul_sub]
      _ ≤ _ := sum_le_sum htarget
  have hsum := htargetSum.trans ((Int.ofNat_le.mpr hworth).trans hownSum)
  have hbound : 2 * (d : ℤ) * w.length ≤
      2 * (p : ℤ) ^ 2 + 4 * p * d + d * ((d : ℤ) - 1) := by
    have hτ : (τ : ℤ) = (p : ℤ) + d := by simp [τ]
    have hchoose := two_mul_choose_two τ
    rw [hτ] at hsum hchoose
    nlinarith only [hsum, two_mul_choose_two p, hchoose]
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.succ_sub_one]
    norm_num only [Nat.cast_succ, add_sub_cancel_right] at hbound
    exact_mod_cast hbound

end AnholcerEtAl2026

namespace AnholcerEtAl2026

open Finset

variable {n m : ℕ}

/-- The turn at zero-based index `k` among the turns of `a`. -/
def rankedTurn (w : List (Fin n)) (a : Fin n) (k : Fin (turnsOf w a).card) : Fin w.length :=
  ((turnsOf w a).orderIsoOfFin rfl k).val

theorem rankedTurn_mem (w : List (Fin n)) (a : Fin n) (k : Fin (turnsOf w a).card) :
    rankedTurn w a k ∈ turnsOf w a := ((turnsOf w a).orderIsoOfFin rfl k).property

theorem rankedTurn_strictMono (w : List (Fin n)) (a : Fin n) :
    StrictMono (rankedTurn w a) := fun _ _ h => ((turnsOf w a).orderIsoOfFin rfl).strictMono h

theorem rankedTurn_card_lt (w : List (Fin n)) (a : Fin n) (k : Fin (turnsOf w a).card) :
    ((turnsOf w a).filter (· < rankedTurn w a k)).card = k.val := by
  let f : Fin (turnsOf w a).card ↪ Fin w.length := ⟨rankedTurn w a, (rankedTurn_strictMono w a).injective⟩
  have heq : (Iio k).map f = (turnsOf w a).filter (· < rankedTurn w a k) := by
    ext t
    simp only [mem_map, mem_Iio, mem_filter]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨rankedTurn_mem w a l, rankedTurn_strictMono w a hl⟩
    · rintro ⟨ht, htk⟩
      let e := (turnsOf w a).orderIsoOfFin rfl
      let l := e.symm ⟨t, ht⟩
      have hlt : rankedTurn w a l = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
      exact ⟨l, (rankedTurn_strictMono w a).lt_iff_lt.mp (hlt ▸ htk), hlt⟩
  rw [← heq, card_map, Fin.card_Iio]

theorem rankedTurn_card_le (w : List (Fin n)) (a : Fin n) (k : Fin (turnsOf w a).card) :
    ((turnsOf w a).filter (· ≤ rankedTurn w a k)).card = k.val + 1 := by
  have heq : (turnsOf w a).filter (· ≤ rankedTurn w a k) =
      insert (rankedTurn w a k) ((turnsOf w a).filter (· < rankedTurn w a k)) := by
    ext t
    simp only [mem_filter, mem_insert, le_iff_lt_or_eq]
    constructor
    · rintro ⟨ht, h | rfl⟩
      · exact Or.inr ⟨ht, h⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨ht, h⟩)
      · exact ⟨rankedTurn_mem w a k, Or.inr rfl⟩
      · exact ⟨ht, Or.inl h⟩
  rw [heq, card_insert_of_notMem (by simp), rankedTurn_card_lt]

/-- The turn at index `k` precedes `t` exactly when more than `k.val` turns precede `t`. -/
theorem rankedTurn_lt_iff (w : List (Fin n)) (a : Fin n) (k : Fin (turnsOf w a).card)
    (t : Fin w.length) : rankedTurn w a k < t ↔ k.val < ((turnsOf w a).filter (· < t)).card := by
  constructor
  · intro h
    rw [← Nat.succ_le_iff]
    change k.val + 1 ≤ _
    rw [← rankedTurn_card_le w a k]
    exact card_le_card fun s hs =>
      mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.trans_lt h⟩
  · intro h
    by_contra! hle
    rw [← rankedTurn_card_lt w a k] at h
    exact (not_lt_of_ge (card_le_card fun s hs =>
      mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.trans_le hle⟩)) h

theorem turnsOf_card_eq_count (w : List (Fin n)) (a : Fin n) : (turnsOf w a).card = w.count a := by
  have h := (List.nodup_finRange w.length).card_eq_countP (P := fun t => w.get t = a)
  rw [List.toFinset_finRange] at h
  have hm : (List.finRange w.length).map w.get = w := by
    simp [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  rw [turnsOf, h]
  calc
    _ = ((List.finRange w.length).map w.get).count a := by
      rw [List.count_eq_countP, List.countP_map]
      simp only [Function.comp_def, Bool.beq_eq_decide_eq]
    _ = _ := congrArg (List.count a) hm

private lemma latePick_sum_higher (ρ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) :
    (∑ g ∈ S, ((S.filter fun t => ρ g < ρ t).card : ℤ)) = (S.card.choose 2 : ℤ) := by
  let T := S.map ρ.toEmbedding
  have hpair : ((S ×ˢ S).filter (fun p => ρ p.1 < ρ p.2)).card = S.card.choose 2 := by
    calc
      _ = ((T ×ˢ T).filter (fun p => p.1 < p.2)).card := by
        apply card_equiv (Equiv.prodCongr ρ ρ)
        rintro ⟨s, t⟩
        simp [T]
      _ = _ := by rw [card_product_filter_lt, card_map]
  rw [← hpair, ← sum_boole (R := ℤ), sum_product]
  exact sum_congr rfl fun g _ => (sum_boole (fun t => ρ g < ρ t) S).symm

/-- A late observer turn at zero-based index `k` bounds the sum of one-based positions
    from that turn onward, provided the target has another turn after its turn at index `k`. -/
theorem late_pick_indexed (w : List (Fin n)) (hw : Universal ⊤ w) (i j : Fin n) (k : ℕ)
    (hi : k < (turnsOf w i).card) (hj : k + 1 < (turnsOf w j).card)
    (hbefore : rankedTurn w j ⟨k, by omega⟩ < rankedTurn w i ⟨k, hi⟩) :
    ∑ t ∈ (turnsOf w i).filter (rankedTurn w i ⟨k, hi⟩ ≤ ·), (t.val + 1) ≤
      ((turnsOf w i).card - (k + 1)) * (w.length + 1) + (k + 1) ^ 2 := by
  classical
  let O := turnsOf w i
  let Q := turnsOf w j
  let u := rankedTurn w i ⟨k, hi⟩
  let v := rankedTurn w j ⟨k, by omega⟩
  let P := O.filter (· < u)
  let T := Q.filter (· ≤ v)
  let R := O \ P
  let A := P ∪ T
  change v < u at hbefore
  have hij : i ≠ j := by
    rintro rfl
    exact (lt_irrefl _ hbefore)
  have hP : P ⊆ O := filter_subset _ _
  have hT : T ⊆ Q := filter_subset _ _
  have hPc : P.card = k := rankedTurn_card_lt w i _
  have hTc : T.card = k + 1 := rankedTurn_card_le w j _
  have hR : R = O.filter (u ≤ ·) := by
    ext t
    simp only [R, P, mem_sdiff, mem_filter, ← not_lt]
    tauto
  have hRc : R.card = O.card - (k + 1) + 1 := by
    have hc := card_sdiff_add_card_eq_card hP
    change R.card + P.card = O.card at hc
    change k < O.card at hi
    omega
  have horder {s t} (hs : s ∈ A) (ht : t ∈ R) : s < t := by
    have hut := (mem_filter.mp (hR ▸ ht)).2
    rcases mem_union.mp hs with hs | hs
    · exact (mem_filter.mp hs).2.trans_le hut
    · exact ((mem_filter.mp hs).2.trans_lt hbefore).trans_le hut
  have hout {t} (ht : t ∈ R) : t ∉ A := fun ha => (lt_irrefl t) (horder ha ht)
  -- Rank the two selected prefixes first, with chronological order inside each block.
  let key (t : Fin w.length) : ℕ ×ₗ Fin w.length := toLex (if t ∈ A then 0 else 1, t)
  obtain ⟨ρ, hρ⟩ := exists_ranking_of_key key
    (fun _ _ h => congrArg (fun p => (ofLex p).2) h)
  have hfirst {s t} (hs : s ∈ A) (ht : t ∉ A) : ρ t < ρ s := by
    rw [hρ, Prod.Lex.lt_iff]
    simp [key, hs, ht]
  have hsame {s t} (h : s ∈ A ↔ t ∈ A) : ρ t < ρ s ↔ s < t := by
    rw [hρ, Prod.Lex.lt_iff]
    by_cases hs : s ∈ A
    · simp [key, hs, h.mp hs]
    · simp [key, hs, mt h.mpr hs]
  obtain ⟨σ, hσ, hrun⟩ := exists_profile_taken_id (turnFn w) i ρ (by
    intro s t hs hst
    have hsO : s ∈ O := mem_filter.mpr ⟨mem_univ _, hs⟩
    by_cases hsA : s ∈ A
    · by_cases htA : t ∈ A
      · exact (hsame (iff_of_true hsA htA)).2 hst
      · exact hfirst hsA htA
    · have hsR : s ∈ R := mem_sdiff.mpr ⟨hsO, fun hp => hsA (mem_union_left _ hp)⟩
      have htA : t ∉ A := fun htA => hst.asymm (horder htA hsR)
      exact (hsame (iff_of_false hsA htA)).2 hst)
  have hbundle (a : Fin n) : bundle σ (turnFn w) a = turnsOf w a := by
    change (turnsOf w a).image (taken σ (turnFn w)) = turnsOf w a
    rw [hrun, image_id]
  obtain ⟨g, hg⟩ : (Q \ T).Nonempty := card_pos.mp (by
    rw [card_sdiff_of_subset hT, hTc]
    change k + 1 < Q.card at hj
    omega)
  have hfair := hw σ i j ((SimpleGraph.top_adj i j).2 hij)
  unfold EFXArc at hfair
  rw [hbundle i, hbundle j] at hfair
  have hworth : worth σ i T ≤ worth σ i O := by
    apply le_trans _ (hfair g (mem_sdiff.mp hg).1)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro t ht
    exact mem_sdiff.mpr ⟨hT ht, by
      rintro htg
      exact (mem_sdiff.mp hg).2 ((mem_singleton.mp htg) ▸ ht)⟩
  let higher (t : Fin w.length) := univ.filter fun s => ρ t < ρ s
  have hval (t : Fin w.length) : (val σ i t : ℤ) + ((higher t).card : ℤ) = w.length := by
    have hc : (higher t).card = (Ioi (ρ t)).card := card_equiv ρ (by simp [higher])
    rw [val, hσ, hc, Fin.card_Ioi]
    have ht := (ρ t).isLt
    omega
  have htail {t} (ht : t ∈ R) : (val σ i t : ℤ) + ((t.val : ℤ) + 1) = w.length + 1 := by
    have heq : higher t = Iio t := by
      ext s
      simp only [higher, mem_filter, mem_univ, true_and, mem_Iio]
      by_cases hs : s ∈ A
      · exact iff_of_true (hfirst hs (hout ht)) (horder hs ht)
      · exact hsame (iff_of_false hs (hout ht))
    have hv := hval t
    rw [heq, Fin.card_Iio] at hv
    linarith only [hv]
  have hown (s : Fin w.length) :
      (val σ i s : ℤ) ≤ w.length - ((P.filter fun t => ρ s < ρ t).card : ℤ) := by
    have hc : ((P.filter fun t => ρ s < ρ t).card : ℤ) ≤ (higher s).card := by
      exact_mod_cast card_le_card (filter_subset_filter (fun t => ρ s < ρ t) (subset_univ P))
    linarith only [hc, hval s]
  have htarget (t : Fin w.length) (ht : t ∈ T) :
      (w.length : ℤ) - k - ((T.filter fun s => ρ t < ρ s).card : ℤ) ≤ val σ i t := by
    have hc : (higher t).card ≤ P.card + (T.filter fun s => ρ t < ρ s).card := by
      refine (card_le_card ?_).trans (card_union_le P (T.filter fun s => ρ t < ρ s))
      intro s hs
      have hr := (mem_filter.mp hs).2
      have hsA : s ∈ A := by
        by_contra hnot
        exact hr.asymm (hfirst (mem_union_right _ ht) hnot)
      exact (mem_union.mp hsA).elim (mem_union_left _) (fun hsT =>
        mem_union_right _ (mem_filter.mpr ⟨hsT, hr⟩))
    rw [hPc] at hc
    have hc' : ((higher t).card : ℤ) ≤ (k : ℤ) + ((T.filter fun s => ρ t < ρ s).card : ℤ) := by
      exact_mod_cast hc
    linarith only [hc', hval t]
  have hownSum : (worth σ i P : ℤ) ≤ (k : ℤ) * w.length - (k.choose 2 : ℤ) := by
    unfold worth
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ s ∈ P, ((w.length : ℤ) - ((P.filter fun t => ρ s < ρ t).card : ℤ)) :=
        sum_le_sum (fun s _ => hown s)
      _ = _ := by rw [sum_sub_distrib, latePick_sum_higher]; simp [hPc]
  have htargetSum : (k + 1 : ℤ) * ((w.length : ℤ) - k) - ((k + 1).choose 2 : ℤ) ≤ worth σ i T := by
    unfold worth
    rw [Nat.cast_sum]
    calc
      _ = ∑ t ∈ T, ((w.length : ℤ) - k - ((T.filter fun s => ρ t < ρ s).card : ℤ)) := by
        simp [sum_sub_distrib, latePick_sum_higher, hTc, mul_sub]
      _ ≤ _ := sum_le_sum htarget
  have hsplit : worth σ i R + worth σ i P = worth σ i O := sum_sdiff hP
  have hsplit' : (worth σ i R : ℤ) + worth σ i P = worth σ i O := by exact_mod_cast hsplit
  have hworth' : (worth σ i T : ℤ) ≤ worth σ i O := by exact_mod_cast hworth
  have hpascal : ((k + 1).choose 2 : ℤ) = (k.choose 2 : ℤ) + k := by
    exact_mod_cast (by simpa [Nat.add_comm] using Nat.choose_succ_succ' k 1 :
      (k + 1).choose 2 = k.choose 2 + k)
  have htailLower : (w.length : ℤ) + 1 - (k + 1 : ℤ) ^ 2 ≤ worth σ i R := by
    nlinarith only [hsplit', hworth', hownSum, htargetSum, hpascal]
  have htailSum : (worth σ i R : ℤ) + ∑ t ∈ R, ((t.val : ℤ) + 1) =
      (R.card : ℤ) * (w.length + 1) := by
    rw [worth, Nat.cast_sum, ← sum_add_distrib]
    simp only [sum_congr rfl (fun t ht => htail ht), sum_const, nsmul_eq_mul]
  have hbound : (∑ t ∈ R, ((t.val : ℤ) + 1)) ≤
      ((O.card - (k + 1) : ℕ) : ℤ) * (w.length + 1) + (k + 1 : ℤ) ^ 2 := by
    rw [hRc, Nat.cast_add, Nat.cast_one] at htailSum
    nlinarith only [htailSum, htailLower]
  rw [← hR]
  exact_mod_cast hbound

/-- If the target's `r`-th turn precedes the observer's `r`-th turn and the target has
    another turn, the sum of the observer's one-based positions from its `r`-th turn onward
    is at most `(w.count i - r) * (w.length + 1) + r^2`. -/
theorem late_pick (w : List (Fin n)) (hw : Universal ⊤ w) (i j : Fin n) (r : ℕ)
    (hr : 1 ≤ r) (hi : r ≤ w.count i) (hj : r < w.count j)
    (hbefore : rankedTurn w j ⟨r - 1, by rw [turnsOf_card_eq_count]; omega⟩ <
      rankedTurn w i ⟨r - 1, by rw [turnsOf_card_eq_count]; omega⟩) :
    ∑ t ∈ (turnsOf w i).filter (rankedTurn w i ⟨r - 1, by rw [turnsOf_card_eq_count]; omega⟩ ≤ ·),
      (t.val + 1) ≤ (w.count i - r) * (w.length + 1) + r ^ 2 := by
  have hindex : r - 1 + 1 = r := by omega
  have hi' : r - 1 < (turnsOf w i).card := by rw [turnsOf_card_eq_count]; omega
  have hj' : r - 1 + 1 < (turnsOf w j).card := by rwa [hindex, turnsOf_card_eq_count]
  simpa only [hindex, turnsOf_card_eq_count] using late_pick_indexed w hw i j (r - 1) hi' hj' hbefore

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

variable {n : ℕ}

private theorem glue_card_turns (w : List (Fin n)) (a : Fin n) :
    (turnsOf w a).card = w.count a := by
  have h := (List.nodup_finRange w.length).card_eq_countP (P := fun t => w.get t = a)
  rw [List.toFinset_finRange] at h
  have hm : (List.finRange w.length).map w.get = w := by
    simp [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  rw [List.count_eq_countP, turnsOf, h]
  calc
    _ = ((List.finRange w.length).map w.get).countP (· == a) := by
      rw [List.countP_map]
      apply List.countP_congr
      simp
    _ = _ := by rw [hm]

private theorem glue_sum_turns (w : List (Fin n)) :
    (∑ a, (turnsOf w a).card) = w.length := by
  simpa only [turnsOf, mem_univ, filter_true, card_univ, Fintype.card_fin] using
    sum_card_fiberwise_eq_card_filter (univ : Finset (Fin w.length)) (univ : Finset (Fin n)) w.get

private theorem glue_sum_prefix (w : List (Fin n)) (S : Finset (Fin w.length)) :
    (∑ a, ((turnsOf w a).filter (· ∈ S)).card) = S.card := by
  have hf (a : Fin n) : (turnsOf w a).filter (· ∈ S) = S.filter (fun t => w.get t = a) := by
    ext t
    simp [turnsOf, and_comm]
  simp only [hf]
  simpa only [mem_univ, filter_true] using
    sum_card_fiberwise_eq_card_filter S (univ : Finset (Fin n)) w.get

private def glueRank (w : List (Fin n)) (a : Fin n) (k : Fin (turnsOf w a).card) : Fin w.length :=
  ((turnsOf w a).orderIsoOfFin rfl k).val

private theorem glue_rank_mem (w : List (Fin n)) (a : Fin n) (k : Fin (turnsOf w a).card) :
    glueRank w a k ∈ turnsOf w a := ((turnsOf w a).orderIsoOfFin rfl k).property

private theorem glue_rank_mono (w : List (Fin n)) (a : Fin n) : StrictMono (glueRank w a) :=
  fun _ _ h => ((turnsOf w a).orderIsoOfFin rfl).strictMono h

private theorem glue_rank_owner (w : List (Fin n)) (a : Fin n) (k : Fin (turnsOf w a).card) :
    w.get (glueRank w a k) = a := by
  simpa [turnsOf] using glue_rank_mem w a k

private theorem glue_sum_pair {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    {u v : α} (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) :
    f u + f v ≤ ∑ t ∈ s, f t := by
  have hsub : ({u, v} : Finset α) ⊆ s := insert_subset hu (singleton_subset_iff.mpr hv)
  simpa [sum_insert, hne] using sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun _ _ _ => Nat.zero_le _)

private theorem glue_pair_turns (w : List (Fin n)) (a : Fin n) (h : (turnsOf w a).card = 2) :
    turnsOf w a = {glueRank w a ⟨0, by omega⟩, glueRank w a ⟨1, by omega⟩} := by
  let s := glueRank w a ⟨0, by omega⟩
  let t := glueRank w a ⟨1, by omega⟩
  have hlt : s < t := glue_rank_mono w a Nat.zero_lt_one
  change turnsOf w a = {s, t}
  apply (eq_of_subset_of_card_le (s := {s, t}) (t := turnsOf w a) ?_ ?_).symm
  · exact insert_subset (glue_rank_mem w a _) (singleton_subset_iff.mpr (glue_rank_mem w a _))
  · calc
      (turnsOf w a).card = 2 := h
      _ ≤ ({s, t} : Finset (Fin w.length)).card := by
        rw [card_insert_of_notMem (by simpa only [mem_singleton] using hlt.ne), card_singleton]

private theorem glue_triple_turns (w : List (Fin n)) (a : Fin n) (h : (turnsOf w a).card = 3) :
    turnsOf w a = {glueRank w a ⟨0, by omega⟩, glueRank w a ⟨1, by omega⟩,
      glueRank w a ⟨2, by omega⟩} := by
  let s := glueRank w a ⟨0, by omega⟩
  let t := glueRank w a ⟨1, by omega⟩
  let u := glueRank w a ⟨2, by omega⟩
  have hst : s < t := glue_rank_mono w a Nat.zero_lt_one
  have htu : t < u := glue_rank_mono w a (Nat.lt_succ_self 1)
  change turnsOf w a = {s, t, u}
  apply (eq_of_subset_of_card_le (s := {s, t, u}) (t := turnsOf w a) ?_ ?_).symm
  · exact insert_subset (glue_rank_mem w a _) (insert_subset (glue_rank_mem w a _)
      (singleton_subset_iff.mpr (glue_rank_mem w a _)))
  · calc
      (turnsOf w a).card = 3 := h
      _ ≤ ({s, t, u} : Finset (Fin w.length)).card := by
        rw [card_insert_of_notMem (by simp [hst.ne, (hst.trans htu).ne]),
          card_insert_of_notMem (by simp [htu.ne]), card_singleton]

-- The ranks are definitionally the order-isomorphism ranks used by `late_pick_indexed`.
private abbrev GlueLatePick (w : List (Fin n)) : Prop :=
  ∀ (i j : Fin n) (k : ℕ) (hi : k < (turnsOf w i).card) (hj : k + 1 < (turnsOf w j).card),
    glueRank w j ⟨k, by omega⟩ < glueRank w i ⟨k, hi⟩ →
    (∑ t ∈ (turnsOf w i).filter (glueRank w i ⟨k, hi⟩ ≤ ·), (t.val + 1)) ≤
      ((turnsOf w i).card - (k + 1)) * (w.length + 1) + (k + 1) ^ 2

private abbrev GlueCountGap (w : List (Fin n)) : Prop :=
  ∀ (i j : Fin n) (d : ℕ), (turnsOf w i).card + d < (turnsOf w j).card →
    let p := (turnsOf w i).card
    2 * d * w.length ≤ 2 * p ^ 2 + 4 * p * d + d * (d - 1)

private abbrev GlueSingleTriple (w : List (Fin n)) : Prop :=
  5 ≤ n → w.length = 2 * n + 1 → ∀ T : Fin n, (∀ a ≠ T, w.count a = 2) →
    ∀ t₁ t₂ t₃ : Fin w.length, t₁ < t₂ → t₂.val + 2 = w.length → t₃.val + 1 = w.length →
    turnsOf w T = {t₁, t₂, t₃} → ¬ Universal (⊤ : SimpleGraph (Fin n)) w

private theorem glue_count_gap_one (w : List (Fin n)) (hgap : GlueCountGap w) {a b : Fin n}
    {p : ℕ} (ha : (turnsOf w a).card = p) (hb : p + 1 < (turnsOf w b).card) :
    2 * w.length ≤ 2 * p ^ 2 + 4 * p := by
  have hg := hgap a b 1 (ha.symm ▸ hb)
  simpa [ha] using hg

private theorem glue_nonempty (w : List (Fin n)) (hm : n < w.length) (hgap : GlueCountGap w) :
    ∀ a, 0 < (turnsOf w a).card := by
  have hex : ∃ b, 1 < (turnsOf w b).card := by
    by_contra! h
    have hw := calc
      w.length = ∑ b, (turnsOf w b).card := (glue_sum_turns w).symm
      _ ≤ ∑ _ : Fin n, 1 := sum_le_sum fun b _ => h b
      _ = n := by simp
    omega
  intro a
  by_contra! ha
  obtain ⟨b, hb⟩ := hex
  have hg := glue_count_gap_one w hgap (a := a) (p := 0) (by omega) hb
  omega

private theorem glue_small (w : List (Fin n)) (hn : 4 ≤ n)
    (hlo : n + 2 ≤ w.length) (hhi : w.length ≤ 2 * n - 2)
    (hpos : ∀ a, 0 < (turnsOf w a).card) (hgap : GlueCountGap w) (hlate : GlueLatePick w) : False := by
  classical
  let c (a : Fin n) := (turnsOf w a).card
  have hsum : ∑ a, c a = w.length := glue_sum_turns w
  have hpos' (a : Fin n) : 0 < c a := hpos a
  obtain ⟨s, hs⟩ : ∃ s, c s = 1 := by
    by_contra! h
    have h2 : 2 * n ≤ w.length := calc
      _ = ∑ _ : Fin n, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ a, c a := sum_le_sum fun a _ => by have := hpos' a; have := h a; omega
      _ = _ := hsum
    omega
  have hcap (a : Fin n) : c a ≤ 2 := by
    by_contra! ha
    have hg := glue_count_gap_one w hgap hs (b := a) (show 1 + 1 < c a by omega)
    omega
  let P := univ.filter (fun a : Fin n => 1 < c a)
  have hP : P.Nonempty := by
    by_contra h
    have hup (a : Fin n) : c a ≤ 1 := by
      by_contra! ha
      exact h ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    have hw := calc
      w.length = ∑ a, c a := hsum.symm
      _ ≤ ∑ _ : Fin n, 1 := sum_le_sum fun a _ => hup a
      _ = n := by simp
    omega
  let first (a : Fin n) := glueRank w a ⟨0, hpos a⟩
  obtain ⟨a, haP, hfirst⟩ := exists_min_image P first hP
  let f := first a
  have howner (b : Fin n) : w.get (first b) = b := glue_rank_owner w b _
  have hdistinct (b : Fin n) (hb : b ≠ a) : f ≠ first b := by
    intro h
    exact hb ((howner b).symm.trans ((congrArg w.get h).symm.trans (howner a)))
  have ha : c a = 2 := by have := (mem_filter.mp haP).2; have := hcap a; omega
  have hsingles (b : Fin n) (hb : c b = 1) : first b < f := by
    have hne : b ≠ a := by intro h; rw [h, ha] at hb; omega
    by_contra! h
    have hlt : f < first b := lt_of_le_of_ne h (hdistinct b hne)
    have hbound := hlate b a 0 (hpos b) (show 0 + 1 < c a by omega) hlt
    have hmem : first b ∈ (turnsOf w b).filter (first b ≤ ·) :=
      mem_filter.mpr ⟨glue_rank_mem w b _, le_rfl⟩
    have hsingle := single_le_sum (f := fun t : Fin w.length => t.val + 1)
      (fun _ _ => Nat.zero_le _) hmem
    change (∑ t ∈ (turnsOf w b).filter (first b ≤ ·), (t.val + 1)) ≤
      (c b - (0 + 1)) * (w.length + 1) + (0 + 1) ^ 2 at hbound
    have hlt' : f.val < (first b).val := hlt
    simp [hb] at hbound
    omega
  -- A singleton supplies one turn before `f`, and a pair already supplies two turns.
  have hprefix : 2 * n ≤ w.length + f.val := calc
    _ = ∑ _ : Fin n, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ b, (c b + ((turnsOf w b).filter (· ∈ Iio f)).card) := by
      apply sum_le_sum
      intro b _
      by_cases hb : c b = 1
      · have hbefore : 0 < ((turnsOf w b).filter (· ∈ Iio f)).card :=
          card_pos.mpr ⟨first b, mem_filter.mpr ⟨glue_rank_mem w b _, mem_Iio.mpr (hsingles b hb)⟩⟩
        omega
      · have := hpos' b
        omega
    _ = _ := by rw [sum_add_distrib, hsum, glue_sum_prefix, Fin.card_Iio]
  obtain ⟨b, hbne, hb⟩ : ∃ b, b ≠ a ∧ 1 < c b := by
    by_contra! h
    have hrest : (∑ b ∈ univ.erase a, c b) ≤ n - 1 := calc
      _ ≤ ∑ _ ∈ univ.erase a, 1 := sum_le_sum fun b hb => h b (mem_erase.mp hb).1
      _ = _ := by simp
    have hadd := sum_erase_add univ c (mem_univ a)
    rw [hsum] at hadd
    omega
  have haf : f < first b := lt_of_le_of_ne (hfirst b (mem_filter.mpr ⟨mem_univ _, hb⟩)) (hdistinct b hbne)
  let secondB := glueRank w b ⟨1, hb⟩
  have hbs : first b < secondB := glue_rank_mono w b Nat.zero_lt_one
  have hfval : f.val + 2 < w.length := by
    have h1 : f.val < (first b).val := haf
    have h2 : (first b).val < secondB.val := hbs
    have h3 := secondB.isLt
    omega
  let u : Fin w.length := ⟨w.length - 2, by omega⟩
  let v : Fin w.length := ⟨w.length - 1, by omega⟩
  have hfu : f < u := by change f.val < w.length - 2; omega
  have huv : u < v := by change w.length - 2 < w.length - 1; omega
  have hlast : ∃ t : Fin w.length, u ≤ t ∧ w.get t ≠ a := by
    by_cases hu : w.get u = a
    · refine ⟨v, huv.le, fun hv => ?_⟩
      have hsub : ({f, u, v} : Finset (Fin w.length)) ⊆ turnsOf w a := by
        refine insert_subset (glue_rank_mem w a _) (insert_subset ?_ (singleton_subset_iff.mpr ?_))
        · simpa [turnsOf] using hu
        · simpa [turnsOf] using hv
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hfu.ne, (hfu.trans huv).ne]),
        card_insert_of_notMem (by simp [huv.ne]), card_singleton] at hc
      change 1 + 1 + 1 ≤ c a at hc
      omega
    · exact ⟨u, le_rfl, hu⟩
  obtain ⟨t, hut, ht⟩ := hlast
  let d := w.get t
  have htd : t ∈ turnsOf w d := by simp [turnsOf, d]
  have hd : c d = 2 := by
    have hp := hpos' d
    have hc := hcap d
    by_contra! h
    have hone : c d = 1 := by omega
    have hsub : ({first d} : Finset (Fin w.length)) ⊆ turnsOf w d := by simp [first, glue_rank_mem]
    have heq := eq_of_subset_of_card_le hsub (by simpa using hone.le)
    rw [← heq, mem_singleton] at htd
    exact (hsingles d hone).not_ge (by simpa only [htd] using hfu.le.trans hut)
  have hfd : f < first d := lt_of_le_of_ne (hfirst d (mem_filter.mpr ⟨mem_univ _, by omega⟩))
    (hdistinct d ht)
  let e := glueRank w d ⟨1, by change 1 < c d; omega⟩
  have hde : first d < e := glue_rank_mono w d Nat.zero_lt_one
  have hte : t ≤ e := by
    rw [glue_pair_turns w d hd] at htd
    rcases mem_insert.mp htd with he | he
    · exact le_trans (le_of_eq (show t = first d from he)) hde.le
    · exact le_of_eq (show t = e from mem_singleton.mp he)
  have hbound := hlate d a 0 (hpos d) (show 0 + 1 < c a by omega) hfd
  have hsuf := glue_sum_pair ((turnsOf w d).filter (first d ≤ ·)) (fun x => x.val + 1)
    (mem_filter.mpr ⟨glue_rank_mem w d _, le_rfl⟩)
    (mem_filter.mpr ⟨glue_rank_mem w d _, hde.le⟩) hde.ne
  change (∑ t ∈ (turnsOf w d).filter (first d ≤ ·), (t.val + 1)) ≤
    (c d - (0 + 1)) * (w.length + 1) + (0 + 1) ^ 2 at hbound
  change (first d).val + 1 + (e.val + 1) ≤
    ∑ t ∈ (turnsOf w d).filter (first d ≤ ·), (t.val + 1) at hsuf
  have huval : w.length - 2 ≤ e.val := hut.trans hte
  have hfdval : f.val < (first d).val := hfd
  simp [hd] at hbound
  omega

private theorem glue_large (w : List (Fin n)) (hw : Universal ⊤ w) (hn : 4 ≤ n)
    (hlo : 2 * n < w.length) (hhi : w.length ≤ 3 * n) (hstrict : w.length + 5 < 4 * n + 1)
    (hspecial : w.length = 2 * n + 1 → 5 ≤ n)
    (hpos : ∀ a, 0 < (turnsOf w a).card) (hgap : GlueCountGap w) (hlate : GlueLatePick w)
    (hsingle : GlueSingleTriple w) : False := by
  classical
  let c (a : Fin n) := (turnsOf w a).card
  have hsum : ∑ a, c a = w.length := glue_sum_turns w
  have htriple : ∃ a, 2 < c a := by
    by_contra! h
    have hw := calc
      w.length = ∑ a, c a := hsum.symm
      _ ≤ ∑ _ : Fin n, 2 := sum_le_sum fun a _ => h a
      _ = 2 * n := by simp [Nat.mul_comm]
    omega
  have htwo (a : Fin n) : 2 ≤ c a := by
    by_contra! h
    have hpa : 0 < c a := hpos a
    obtain ⟨b, hb⟩ := htriple
    have hg := glue_count_gap_one w hgap (a := a) (b := b) (p := 1)
      (show c a = 1 by omega) hb
    omega
  have hcap (a : Fin n) : c a ≤ 3 := by
    by_cases h : ∃ b, c b = 2
    · obtain ⟨b, hb⟩ := h
      by_contra! ha
      have hg := glue_count_gap_one w hgap hb (b := a) (show 2 + 1 < c a by omega)
      omega
    · push Not at h
      by_contra! ha
      have hgt : (∑ _ : Fin n, 3) < ∑ b, c b := by
        apply sum_lt_sum
        · intro b _
          have := htwo b
          have := h b
          omega
        · exact ⟨a, mem_univ _, ha⟩
      have hgt' : 3 * n < w.length := by simpa [Nat.mul_comm, hsum] using hgt
      omega
  let first (a : Fin n) := glueRank w a ⟨0, by have := htwo a; change 0 < c a; omega⟩
  let second (a : Fin n) := glueRank w a ⟨1, by have := htwo a; change 1 < c a; omega⟩
  have h12 (a : Fin n) : first a < second a := glue_rank_mono w a Nat.zero_lt_one
  obtain ⟨T, _, hlatest⟩ := exists_max_image univ second (⟨⟨0, by omega⟩, mem_univ _⟩ :
    (univ : Finset (Fin n)).Nonempty)
  have howner (a : Fin n) : w.get (second a) = a := glue_rank_owner w a _
  have hbefore (a : Fin n) (ha : a ≠ T) : second a < second T :=
    lt_of_le_of_ne (hlatest a (mem_univ _)) fun he =>
      ha ((howner a).symm.trans ((congrArg w.get he).trans (howner T)))
  -- The prefix through the latest second turn contains at least two turns of each owner.
  have hprefix : 2 * n ≤ (second T).val + 1 := calc
    _ = ∑ _ : Fin n, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ a, ((turnsOf w a).filter (· ∈ Iic (second T))).card := by
      apply sum_le_sum
      intro a _
      have hle := hlatest a (mem_univ _)
      have hsub : ({first a, second a} : Finset (Fin w.length)) ⊆
          (turnsOf w a).filter (· ∈ Iic (second T)) := by
        have h₁ := mem_filter.mpr ⟨glue_rank_mem w a _, mem_Iic.mpr ((h12 a).le.trans hle)⟩
        have h₂ := mem_filter.mpr ⟨glue_rank_mem w a _, mem_Iic.mpr hle⟩
        exact insert_subset h₁ (singleton_subset_iff.mpr h₂)
      have hc := card_le_card hsub
      rwa [card_insert_of_notMem (by simp [(h12 a).ne]), card_singleton] at hc
    _ = _ := by rw [glue_sum_prefix, Fin.card_Iic]
  have hT : c T = 3 := by
    have hloT := htwo T
    have hhiT := hcap T
    by_contra! h
    have hpair : c T = 2 := by omega
    obtain ⟨a, ha⟩ := htriple
    have hne : a ≠ T := by intro he; rw [he, hpair] at ha; omega
    have hbound := hlate T a 1 (show 1 < c T by omega) ha (hbefore a hne)
    have hmem : second T ∈ (turnsOf w T).filter (second T ≤ ·) :=
      mem_filter.mpr ⟨glue_rank_mem w T _, le_rfl⟩
    have hle := single_le_sum (f := fun t : Fin w.length => t.val + 1)
      (fun _ _ => Nat.zero_le _) hmem
    change (∑ t ∈ (turnsOf w T).filter (second T ≤ ·), (t.val + 1)) ≤
      (c T - (1 + 1)) * (w.length + 1) + (1 + 1) ^ 2 at hbound
    simp [hpair] at hbound
    omega
  let third := glueRank w T ⟨2, by change 2 < c T; omega⟩
  have h23 : second T < third := glue_rank_mono w T (Nat.lt_succ_self 1)
  have h23val : (second T).val < third.val := h23
  have hpairs (a : Fin n) (ha : a ≠ T) : c a = 2 := by
    have hloA := htwo a
    by_contra! h
    have hbound := hlate T a 1 (show 1 < c T by omega) (show 1 + 1 < c a by omega) (hbefore a ha)
    have hle := glue_sum_pair ((turnsOf w T).filter (second T ≤ ·)) (fun t => t.val + 1)
      (mem_filter.mpr ⟨glue_rank_mem w T _, le_rfl⟩)
      (mem_filter.mpr ⟨glue_rank_mem w T _, h23.le⟩) h23.ne
    change (∑ t ∈ (turnsOf w T).filter (second T ≤ ·), (t.val + 1)) ≤
      (c T - (1 + 1)) * (w.length + 1) + (1 + 1) ^ 2 at hbound
    change (second T).val + 1 + (third.val + 1) ≤
      ∑ t ∈ (turnsOf w T).filter (second T ≤ ·), (t.val + 1) at hle
    simp [hT] at hbound
    omega
  have hm : w.length = 2 * n + 1 := by
    have hadd := sum_erase_add univ c (mem_univ T)
    have hrest : (∑ a ∈ univ.erase T, c a) = 2 * (n - 1) := by
      rw [sum_congr rfl (fun a ha => hpairs a (mem_erase.mp ha).1)]
      simp [Nat.mul_comm]
    rw [hsum, hrest, hT] at hadd
    omega
  have htlt := third.isLt
  exact hsingle (hspecial hm) hm T (fun a ha => (glue_card_turns w a).symm.trans (hpairs a ha))
    (first T) (second T) third (h12 T) (by omega) (by omega) (glue_triple_turns w T hT) hw

/-- The forbidden-length theorem from the count-gap, late-pick, and single-triple bounds. -/
theorem forbidden_lengths_of_bounds
    (hgap : ∀ {n : ℕ} (w : List (Fin n)), Universal ⊤ w → GlueCountGap w)
    (hlate : ∀ {n : ℕ} (w : List (Fin n)), Universal ⊤ w → GlueLatePick w)
    (hsingle : ∀ {n : ℕ} (w : List (Fin n)), GlueSingleTriple w)
    (n m : ℕ) :
    ((4 ≤ n ∧ n + 2 ≤ m ∧ m ≤ 2 * n - 2) ∨ (4 ≤ n ∧ 2 * n + 2 ≤ m ∧ m ≤ 3 * n - 1) ∨
      (5 ≤ n ∧ (m = 2 * n + 1 ∨ m = 3 * n))) →
    m ∉ spectrum (⊤ : SimpleGraph (Fin n)) := by
  intro hr ⟨w, hm, hw⟩
  have hn : 4 ≤ n := by rcases hr with h | h | h <;> omega
  have hnm : n < w.length := by rcases hr with h | h | ⟨h, h' | h'⟩ <;> omega
  have hpos := glue_nonempty w hnm (hgap w hw)
  rcases hr with h | h | hs
  · exact glue_small w hn (by omega) (by omega) hpos (hgap w hw) (hlate w hw)
  · exact glue_large w hw hn (by omega) (by omega) (by omega) (by omega)
      hpos (hgap w hw) (hlate w hw) (hsingle w)
  · rcases hs with ⟨hn5, h | h⟩ <;>
      exact glue_large w hw hn (by omega) (by omega) (by omega) (by omega)
        hpos (hgap w hw) (hlate w hw) (hsingle w)

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

private theorem singleTriple_pair {n : ℕ} (w : List (Fin n)) (a : Fin n)
    (ha : w.count a = 2) :
    ∃ s t : Fin w.length, s < t ∧ turnsOf w a = {s, t} := by
  have h := (List.nodup_finRange w.length).card_eq_countP (P := fun t => w.get t = a)
  rw [List.toFinset_finRange] at h
  have hm : (List.finRange w.length).map w.get = w := by
    simp [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  have hc : (turnsOf w a).card = w.count a := by
    rw [turnsOf, h]
    calc
      _ = ((List.finRange w.length).map w.get).count a := by
        rw [List.count_eq_countP, List.countP_map]
        simp only [Function.comp_def, Bool.beq_eq_decide_eq]
      _ = _ := congrArg (List.count a) hm
  obtain ⟨s, t, hne, hst⟩ := card_eq_two.mp (hc.trans ha)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨s, t, hlt, hst⟩
  · exact ⟨t, s, hgt, hst.trans (by ext u; simp [or_comm])⟩

private theorem singleTriple_gain_nonneg {n : ℕ} (w : List (Fin n))
    (i j : Fin n) (g : Fin w.length) : 0 ≤ liftGain w 1 i j g := by
  rw [liftGain, sub_nonneg]
  exact le_sup' (f := walk w 1 i j) (mem_Icc.mpr ⟨le_rfl, g.isLt⟩)

private theorem singleTriple_gain_at {n : ℕ} (w : List (Fin n)) (i j : Fin n)
    (g t : Fin w.length) (hgt : g < t) (ht : eps w 1 i j t = 1)
    (hown : ∀ s, g < s → s ≤ t → w.get s ≠ i) : 1 ≤ liftGain w 1 i j g := by
  let A := univ.filter (fun s : Fin w.length => s.val < g.val + 1)
  let B := univ.filter (fun s : Fin w.length => s.val < t.val + 1)
  have hmem (s : Fin w.length) : s ∈ B \ A ↔ g < s ∧ s ≤ t := by
    simp only [A, B, mem_sdiff, mem_filter, mem_univ, true_and,
      Fin.lt_def, Fin.le_iff_val_le_val]
    omega
  have hle : g.val ≤ t.val := hgt.le
  have hAB : A ⊆ B := by
    intro s hs
    have hs' := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_univ _, hs'.trans_le (Nat.succ_le_succ hle)⟩
  have hgain : 1 ≤ ∑ s ∈ B \ A, eps w 1 i j s := by
    rw [← ht]
    apply single_le_sum _ ((hmem t).mpr ⟨hgt, le_rfl⟩)
    intro s hs
    obtain ⟨hgs, hst⟩ := (hmem s).mp hs
    rw [eps, if_neg (hown s hgs hst)]
    split_ifs <;> decide
  have hadd := sum_sdiff (f := eps w 1 i j) hAB
  change (∑ s ∈ B \ A, eps w 1 i j s) + walk w 1 i j (g.val + 1) =
    walk w 1 i j (t.val + 1) at hadd
  have hcut : 1 ≤ walk w 1 i j (t.val + 1) - walk w 1 i j (g.val + 1) := by
    omega
  have hsup := le_sup' (f := walk w 1 i j)
    (mem_Icc.mpr ⟨Nat.succ_le_succ hle, t.isLt⟩)
  unfold liftGain
  exact hcut.trans (sub_le_sub_right hsup _)

/-- The single-triple case of the forbidden length `2 * n + 1` for the complete graph.
The triple owner's three turns are `t₁ < t₂ < t₃`, with `t₂` and `t₃` the final two turns. -/
theorem forbidden_single_triple
    (universal_iff_exact : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)),
      Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
        (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX))
    {n : ℕ} (hn : 5 ≤ n) (w : List (Fin n)) (hm : w.length = 2 * n + 1)
    (T : Fin n) (hpairs : ∀ a ≠ T, w.count a = 2)
    (t₁ t₂ t₃ : Fin w.length) (ht₁₂ : t₁ < t₂)
    (ht₂ : t₂.val + 2 = w.length) (ht₃ : t₃.val + 1 = w.length)
    (hT : turnsOf w T = {t₁, t₂, t₃}) : ¬ Universal (⊤ : SimpleGraph (Fin n)) w := by
  classical
  intro hu
  have harc := (universal_iff_exact (⊤ : SimpleGraph (Fin n)) w).mp hu
  have ht₂₃ : t₂ < t₃ := by change t₂.val < t₃.val; omega
  have hmem (a : Fin n) (s : Fin w.length) : s ∈ turnsOf w a ↔ w.get s = a := by
    simp [turnsOf]
  have hTget (s : Fin w.length) : w.get s = T ↔ s = t₁ ∨ s = t₂ ∨ s = t₃ := by
    rw [← hmem, hT]
    simp
  have hT₁ : t₁ ∈ turnsOf w T := by rw [hT]; simp
  have hT₂ : t₂ ∈ turnsOf w T := by rw [hT]; simp
  have hT₃ : t₃ ∈ turnsOf w T := by rw [hT]; simp
  have hTne : (turnsOf w T).Nonempty := ⟨t₃, hT₃⟩
  have hmaxT : (turnsOf w T).max' hTne = t₃ := by
    refine (max'_eq_iff _ _ _).mpr ⟨hT₃, ?_⟩
    intro s hs
    rcases (hTget s).mp ((hmem T s).mp hs) with rfl | rfl | rfl
    · exact (ht₁₂.trans ht₂₃).le
    · exact ht₂₃.le
    · exact le_rfl
  have hc₂ : cval w t₂ = 2 := by unfold cval; omega
  have hc₃ : cval w t₃ = 1 := by unfold cval; omega
  have hF : F w T = cval w t₁ + (2 + 1) := by
    have h₁ : t₁ ∉ ({t₂, t₃} : Finset (Fin w.length)) := by
      simp [ht₁₂.ne, (ht₁₂.trans ht₂₃).ne]
    have h₂ : t₂ ∉ ({t₃} : Finset (Fin w.length)) := by simp [ht₂₃.ne]
    rw [F, hT, sum_insert h₁, sum_insert h₂, sum_singleton, hc₂, hc₃]
  have hTbefore (s : Fin w.length) (hs : s < t₁) : w.get s ≠ T := by
    intro h
    rcases (hTget s).mp h with rfl | rfl | rfl
    · exact (lt_irrefl _) hs
    · exact (not_lt_of_ge ht₁₂.le) hs
    · exact (not_lt_of_ge (ht₁₂.trans ht₂₃).le) hs
  have hLam (i j : Fin n) : 0 ≤ Lam w 1 i j :=
    sum_nonneg fun g _ => singleTriple_gain_nonneg w i j g

  -- The triple owner must be able to match the retained value of turn zero.
  have ht₁ : t₁.val ≤ 3 := by
    by_cases hz : t₁.val = 0
    · omega
    let z : Fin w.length := ⟨0, by omega⟩
    have hzt : z < t₁ := by change 0 < t₁.val; omega
    let a := w.get z
    have haT : a ≠ T := hTbefore z hzt
    obtain ⟨u, v, huv, huvset⟩ := singleTriple_pair w a (hpairs a haT)
    have hzmem : z ∈ turnsOf w a := (hmem a z).mpr rfl
    rw [huvset] at hzmem
    have hzu : z = u := by
      rcases mem_insert.mp hzmem with h | h
      · exact h
      · have hzv := mem_singleton.mp h
        have hvzero : v.val = 0 := (congrArg Fin.val hzv).symm
        have huv' : u.val < v.val := huv
        omega
    have hv : v ∈ turnsOf w a := by rw [huvset]; simp
    have hane : (turnsOf w a).Nonempty := ⟨v, hv⟩
    have hmaxa : (turnsOf w a).max' hane = v := by
      refine (max'_eq_iff _ _ _).mpr ⟨hv, ?_⟩
      intro s hs
      rw [huvset] at hs
      rcases mem_insert.mp hs with rfl | hs
      · exact huv.le
      · rw [mem_singleton.mp hs]
    have hFa : F w a = w.length + cval w v := by
      have hu' : u ∉ ({v} : Finset (Fin w.length)) := by simp [huv.ne]
      rw [F, huvset, sum_insert hu', sum_singleton, ← hzu]
      simp [cval, z]
    have h := harc T a ((SimpleGraph.top_adj T a).mpr haT.symm) hane
    rw [hmaxa, hFa, hF] at h
    have hl := hLam T a
    unfold cval at h
    omega

  -- Some agent is absent from the first four turns.
  let four : Fin w.length := ⟨4, by omega⟩
  have hsmall : ((Iio four).image w.get).card < (univ : Finset (Fin n)).card := by
    have hcard : ((Iio four).image w.get).card ≤ 4 :=
      card_image_le.trans_eq (Fin.card_Iio four)
    simpa only [card_univ, Fintype.card_fin] using (show ((Iio four).image w.get).card < n by omega)
  obtain ⟨Q, _, hQ⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have hQlate (s : Fin w.length) (hs : w.get s = Q) : 4 ≤ s.val := by
    by_contra! h
    exact hQ (mem_image.mpr ⟨s, mem_Iio.mpr h, hs⟩)
  have hQT : Q ≠ T := by
    intro e
    have ht : w.get t₁ = Q := ((hmem T t₁).mp hT₁).trans e.symm
    have h := hQlate t₁ ht
    omega
  obtain ⟨q₁, q₂, hq₁₂, hQset⟩ := singleTriple_pair w Q (hpairs Q hQT)
  have hQget (s : Fin w.length) : w.get s = Q ↔ s = q₁ ∨ s = q₂ := by
    rw [← hmem, hQset]
    simp
  have hq₁ := hQlate q₁ ((hQget q₁).mpr (by exact Or.inl (Eq.refl q₁)))
  have htq : t₁ < q₁ := by change t₁.val < q₁.val; omega
  have hqt : q₂ < t₂ := by
    have hn₂ : q₂.val ≠ t₂.val := by
      intro e
      have h := (hQget t₂).mpr (Or.inr (Fin.ext e).symm)
      exact hQT (h.symm.trans ((hmem T t₂).mp hT₂))
    have hn₃ : q₂.val ≠ t₃.val := by
      intro e
      have h := (hQget t₃).mpr (Or.inr (Fin.ext e).symm)
      exact hQT (h.symm.trans ((hmem T t₃).mp hT₃))
    change q₂.val < t₂.val
    have := q₂.isLt
    omega
  have hQbefore (s : Fin w.length) (hs : s < q₁) : w.get s ≠ Q := by
    intro h
    rcases (hQget s).mp h with rfl | rfl
    · exact (lt_irrefl _) hs
    · exact (not_lt_of_ge hq₁₂.le) hs
  have hQafter (s : Fin w.length) (hs : q₂ < s) : w.get s ≠ Q := by
    intro h
    rcases (hQget s).mp h with rfl | rfl
    · exact (not_lt_of_ge hq₁₂.le) hs
    · exact (lt_irrefl _) hs
  have hweight (s : Fin w.length) (hs : s ∈ turnsOf w T) (hst : s < t₃) :
      eps w 1 Q T s = 1 := by
    have hn : w.get s ≠ Q := by rw [(hmem T s).mp hs]; exact hQT.symm
    have hkeep : s ∉ lastTurns w 1 T := by
      intro hd
      have hpos : 0 < ((turnsOf w T).filter (s < ·)).card :=
        card_pos.mpr ⟨t₃, mem_filter.mpr ⟨hT₃, hst⟩⟩
      exact (not_lt_of_ge hpos) (mem_filter.mp hd).2
    rw [eps, if_neg hn, if_pos (And.intro hs hkeep)]

  -- Each turn in either interval gains at least one by the next retained triple turn.
  let E := Iio t₁
  let L := Ioo q₂ t₂
  have hE (g : Fin w.length) (hg : g ∈ E) : 1 ≤ liftGain w 1 Q T g :=
    singleTriple_gain_at w Q T g t₁ (mem_Iio.mp hg) (hweight t₁ hT₁ (ht₁₂.trans ht₂₃))
      (fun s _ hs => hQbefore s (hs.trans_lt htq))
  have hL (g : Fin w.length) (hg : g ∈ L) : 1 ≤ liftGain w 1 Q T g :=
    singleTriple_gain_at w Q T g t₂ (mem_Ioo.mp hg).2 (hweight t₂ hT₂ ht₂₃)
      (fun s hgs _ => hQafter s ((mem_Ioo.mp hg).1.trans hgs))
  have hdisj : Disjoint E L := by
    rw [disjoint_left]
    intro g he hl
    exact ((mem_Iio.mp he).trans (htq.trans hq₁₂)).not_gt (mem_Ioo.mp hl).1
  have hout : E ∪ L ⊆ univ.filter (fun g : Fin w.length => w.get g ≠ Q ∧ w.get g ≠ T) := by
    intro g hg
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hg with he | hl
    · have hgt : g < t₁ := mem_Iio.mp he
      exact ⟨hQbefore g (hgt.trans htq), hTbefore g hgt⟩
    · obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hl
      refine ⟨hQafter g hlo, fun h => ?_⟩
      rcases (hTget g).mp h with rfl | rfl | rfl
      · exact (not_lt_of_ge (htq.trans hq₁₂).le) hlo
      · exact (lt_irrefl _) hhi
      · exact (not_lt_of_ge ht₂₃.le) hhi
  have hcharge : (E.card : ℤ) + L.card ≤ Lam w 1 Q T := calc
    _ = ∑ _ ∈ E ∪ L, (1 : ℤ) := by rw [sum_union hdisj]; simp
    _ ≤ ∑ g ∈ E ∪ L, liftGain w 1 Q T g :=
      sum_le_sum fun g hg => (mem_union.mp hg).elim (hE g) (hL g)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hout fun g _ _ =>
      singleTriple_gain_nonneg w Q T g
  have hecard : E.card = t₁.val := Fin.card_Iio _
  have hlcard : L.card = t₂.val - q₂.val - 1 := Fin.card_Ioo _ _
  have hFQ : F w Q = cval w q₁ + cval w q₂ := by
    have hq : q₁ ∉ ({q₂} : Finset (Fin w.length)) := by simp [hq₁₂.ne]
    rw [F, hQset, sum_insert hq, sum_singleton]
  have h := harc Q T ((SimpleGraph.top_adj Q T).mpr hQT) hTne
  rw [hmaxT, hc₃, hF, hFQ] at h
  rw [hecard, hlcard] at hcharge
  have hq₂lt := q₂.isLt
  have ht₁lt := t₁.isLt
  have hq₁lt := q₁.isLt
  have hqt' : q₂.val < t₂.val := hqt
  unfold cval at h
  omega

end AnholcerEtAl2026

open AnholcerEtAl2026

theorem solution
    (n m : ℕ) :
    ((4 ≤ n ∧ n + 2 ≤ m ∧ m ≤ 2 * n - 2) ∨ (4 ≤ n ∧ 2 * n + 2 ≤ m ∧ m ≤ 3 * n - 1) ∨
      (5 ≤ n ∧ (m = 2 * n + 1 ∨ m = 3 * n))) →
    m ∉ spectrum (⊤ : SimpleGraph (Fin n)) := by
  apply forbidden_lengths_of_bounds (fun w hw => count_gap w hw) (fun w hw => late_pick_indexed w hw) ?_
  intro k w hn
  exact forbidden_single_triple universal_iff_exact hn w
