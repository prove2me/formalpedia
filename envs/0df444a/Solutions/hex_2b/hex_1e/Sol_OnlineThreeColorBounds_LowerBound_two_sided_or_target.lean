-- Prove2me | solution 1 for OnlineThreeColorBounds.LowerBound.two_sided_or_target
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:09:59.436116+00:00
-- url     : https://prove2.me/submissions/eeabeda1-1fe3-4fc3-8ced-2df3fea2a81d

import Definitions.hex_3a.hex_61.Def_OnlineThreeColorBounds_LowerBound_Construction
set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

theorem neighborsAt_append_lt (h e : History) (i : ℕ) (hi : i < h.length) :
    neighborsAt (h ++ e) i = neighborsAt h i := by
  unfold neighborsAt; rw [List.getD_append _ _ _ _ hi]

theorem colorsAt_append_lt (h e : History) (i : ℕ) (hi : i < h.length) :
    colorsAt (h ++ e) i = colorsAt h i := by
  unfold colorsAt; rw [List.getD_append _ _ _ _ hi]

theorem neighborsAt_append_self (h : History) (s x : Finset ℕ) :
    neighborsAt (h ++ [(s, x)]) h.length = s := by
  unfold neighborsAt; rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem colorsAt_append_self (h : History) (s x : Finset ℕ) :
    colorsAt (h ++ [(s, x)]) h.length = x := by
  unfold colorsAt; rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem colorsAt_of_ge (h : History) (i : ℕ) (hi : h.length ≤ i) : colorsAt h i = ∅ := by
  unfold colorsAt; rw [List.getD_eq_default _ _ hi]

theorem neighborsAt_of_ge (h : History) (i : ℕ) (hi : h.length ≤ i) : neighborsAt h i = ∅ := by
  unfold neighborsAt; rw [List.getD_eq_default _ _ hi]

theorem neighborsAt_take (h : History) (k i : ℕ) (hi : i < k) :
    neighborsAt (h.take k) i = neighborsAt h i := by
  unfold neighborsAt
  rcases lt_or_ge i h.length with h1 | h1
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h1]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h1]

theorem colorsAt_take (h : History) (k i : ℕ) (hi : i < k) :
    colorsAt (h.take k) i = colorsAt h i := by
  unfold colorsAt
  rcases lt_or_ge i h.length with h1 | h1
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h1]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h1]

theorem colorsAt_subset_allColors (h : History) (i : ℕ) : colorsAt h i ⊆ allColors h := by
  rcases lt_or_ge i h.length with h1 | h1
  · intro c hc; unfold allColors; exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 h1, hc⟩
  · rw [colorsAt_of_ge _ _ h1]; exact Finset.empty_subset _

theorem allColors_append_mono (h e : History) : allColors h ⊆ allColors (h ++ e) := by
  intro c hc
  unfold allColors at hc ⊢
  obtain ⟨i, hi, hc⟩ := Finset.mem_biUnion.1 hc
  have hi' := Finset.mem_range.1 hi
  refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by simp; omega), ?_⟩
  rw [colorsAt_append_lt _ _ _ hi']; exact hc

theorem colorCount_append_mono (h e : History) : colorCount h ≤ colorCount (h ++ e) :=
  Finset.card_le_card (allColors_append_mono h e)

def LegalRule (t : ℕ) (A : OnlineRule) : Prop := ∀ h s, LegalResponse t h s (A h s)

def fresh (t : ℕ) (h : History) : Finset ℕ :=
  (Finset.range t).image (fun i => i + ((allColors h).sup id + 1))

theorem fresh_legal (t : ℕ) (h : History) (s : Finset ℕ) : LegalResponse t h s (fresh t h) := by
  refine ⟨?_, ?_⟩
  · unfold fresh; rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]; simp
  · intro j _
    rw [Finset.disjoint_left]
    intro c hc hc'
    unfold fresh at hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
    have := Finset.le_sup (f := id) (colorsAt_subset_allColors h j hc')
    simp only [id] at this; omega

def freshRule (t : ℕ) : OnlineRule := fun h _ => fresh t h

theorem freshRule_legal (t : ℕ) : LegalRule t (freshRule t) := fun h s => fresh_legal t h s

def Consistent (A : OnlineRule) (h : History) : Prop :=
  ∀ i < h.length, neighborsAt h i ⊆ Finset.range i ∧
    colorsAt h i = A (h.take i) (neighborsAt h i)

theorem take_append_le (h e : History) (i : ℕ) (hi : i ≤ h.length) :
    (h ++ e).take i = h.take i := List.take_append_of_le_length hi

theorem take_length_append (h e : History) : (h ++ e).take h.length = h := by simp

theorem legal_prefix {t : ℕ} {h e : History} (hl : LegalHistory t (h ++ e)) : LegalHistory t h := by
  intro i hi
  have hi' : i < (h ++ e).length := by simp; omega
  obtain ⟨h1, h2⟩ := hl i hi'
  rw [neighborsAt_append_lt _ _ _ hi] at h1 h2
  rw [colorsAt_append_lt _ _ _ hi, take_append_le _ _ _ hi.le] at h2
  exact ⟨h1, h2⟩

theorem legal_snoc {t : ℕ} {h : History} {s x : Finset ℕ} (hl : LegalHistory t h)
    (hs : s ⊆ Finset.range h.length) (hx : LegalResponse t h s x) :
    LegalHistory t (h ++ [(s, x)]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i h.length with h1 | h1
  · rw [neighborsAt_append_lt _ _ _ h1, colorsAt_append_lt _ _ _ h1, take_append_le _ _ _ h1.le]
    exact hl i h1
  · have : i = h.length := by omega
    subst this
    rw [neighborsAt_append_self, colorsAt_append_self, take_length_append]
    exact ⟨hs, hx⟩

theorem feed_append (A : OnlineRule) (h0 : History) (l1 l2 : List (Finset ℕ)) :
    feed A h0 (l1 ++ l2) = feed A (feed A h0 l1) l2 := by
  induction l1 generalizing h0 with
  | nil => rfl
  | cons s ss ih => exact ih _

theorem feed_prefix (A : OnlineRule) (h0 : History) (l : List (Finset ℕ)) :
    ∃ e, feed A h0 l = h0 ++ e := by
  induction l generalizing h0 with
  | nil => exact ⟨[], by simp [feed]⟩
  | cons s ss ih =>
    obtain ⟨e, he⟩ := ih (h0 ++ [(s, A h0 s)])
    exact ⟨[(s, A h0 s)] ++ e, by simp only [feed]; rw [he]; simp⟩

theorem feed_legal (t : ℕ) (A : OnlineRule) (hA : LegalRule t A) (h0 : History)
    (l : List (Finset ℕ)) (hl0 : LegalHistory t h0)
    (hl : ∀ j (hj : j < l.length), l[j] ⊆ Finset.range (h0.length + j)) :
    LegalHistory t (feed A h0 l) := by
  induction l generalizing h0 with
  | nil => exact hl0
  | cons s ss ih =>
    simp only [feed]
    apply ih
    · have h0 := hl 0 (by simp)
      rw [List.getElem_cons_zero, Nat.add_zero] at h0
      exact legal_snoc hl0 h0 (hA _ _)
    · intro j hj
      have := hl (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem earlierNeighbors_subset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    earlierNeighbors G v ⊆ Finset.range v.val := by
  intro x hx
  unfold earlierNeighbors at hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨w, ⟨hw, _⟩, rfl⟩ := hx
  exact Finset.mem_range.2 hw

theorem earlierNeighbors_historyGraph (h : History) (v : Fin h.length)
    (hv : neighborsAt h v.val ⊆ Finset.range v.val) :
    earlierNeighbors (historyGraph h) v = neighborsAt h v.val := by
  ext x
  unfold earlierNeighbors
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨hw, hadj⟩, rfl⟩
    have := hadj.2
    rwa [min_eq_left hw.le, max_eq_right hw.le] at this
  · intro hx
    have hxv : x < v.val := Finset.mem_range.1 (hv hx)
    refine ⟨⟨x, by omega⟩, ⟨hxv, ?_, ?_⟩, rfl⟩
    · intro he; rw [← he] at hxv; exact lt_irrefl _ hxv
    · show min x v.val ∈ neighborsAt h (max x v.val)
      rwa [min_eq_left hxv.le, max_eq_right hxv.le]

theorem feed_take (A : OnlineRule) (h : History) (hc : Consistent A h) :
    ∀ k (hk : k ≤ h.length),
      feed A [] (List.ofFn (fun i : Fin k => neighborsAt h i.val)) = h.take k := by
  intro k
  induction k with
  | zero => intro _; simp [feed]
  | succ k ih =>
    intro hk
    rw [List.ofFn_succ', List.concat_eq_append, feed_append]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    simp only [feed]
    have hk' : k < h.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hk']
    simp only [Option.toList_some]
    congr 1
    rw [← (hc k hk').2]
    unfold neighborsAt colorsAt
    rw [List.getD_eq_getElem _ _ hk']

theorem run_historyGraph (A : OnlineRule) (h : History) (hc : Consistent A h) :
    run A (historyGraph h) = h := by
  unfold run
  have : (List.ofFn (earlierNeighbors (historyGraph h))) =
      List.ofFn (fun i : Fin h.length => neighborsAt h i.val) := by
    congr 1; funext i; exact earlierNeighbors_historyGraph h i (hc i i.isLt).1
  rw [this, feed_take A h hc h.length le_rfl, List.take_length]

theorem prefix_colorable (h e : History) (k : ℕ)
    (hk : (historyGraph (h ++ e)).Colorable k) : (historyGraph h).Colorable k := by
  have hle : h.length ≤ (h ++ e).length := by simp
  refine SimpleGraph.Colorable.of_hom ⟨Fin.castLE hle, ?_⟩ hk
  intro u v huv
  refine ⟨fun he => huv.1 (Fin.ext (by simpa using congrArg Fin.val he)), ?_⟩
  have hm : max u.val v.val < h.length := max_lt u.isLt v.isLt
  show min u.val v.val ∈ neighborsAt (h ++ e) (max u.val v.val)
  rw [neighborsAt_append_lt _ _ _ hm]; exact huv.2

theorem colorable_congr (h h' : History) (k : ℕ) (hl : h.length = h'.length)
    (hn : ∀ i, neighborsAt h i = neighborsAt h' i)
    (hk : (historyGraph h).Colorable k) : (historyGraph h').Colorable k := by
  refine SimpleGraph.Colorable.of_hom ⟨Fin.cast hl.symm, ?_⟩ hk
  intro u v huv
  refine ⟨fun he => huv.1 (Fin.ext (by simpa using congrArg Fin.val he)), ?_⟩
  show min u.val v.val ∈ neighborsAt h (max u.val v.val)
  rw [hn]; exact huv.2

def padG {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := ∃ hu : u.val < m, ∃ hv : v.val < m, G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
  symm := ⟨fun u v ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun u ⟨_, _, h⟩ => h.ne rfl⟩

theorem padG_colorable {m n k : ℕ} (G : SimpleGraph (Fin m)) (hk : 1 ≤ k) (hG : G.Colorable k) :
    (padG G n).Colorable k := by
  obtain ⟨C⟩ := hG
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v.val < m then C ⟨v.val, hv⟩ else ⟨0, hk⟩) ?_⟩
  intro u v ⟨hu, hv, hadj⟩
  simp only [hu, hv, dite_true]
  exact C.valid hadj

theorem earlierNeighbors_padG {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) (i : ℕ)
    (hi : i < m) (hin : i < n) :
    earlierNeighbors (padG G n) ⟨i, hin⟩ = earlierNeighbors G ⟨i, hi⟩ := by
  ext x
  unfold earlierNeighbors
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨hw, hu, hv, hadj⟩, rfl⟩
    exact ⟨⟨w.val, hu⟩, ⟨hw, hadj⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hadj⟩, rfl⟩
    exact ⟨⟨w.val, by have := w.isLt; omega⟩, ⟨hw, w.isLt, hi, hadj⟩, rfl⟩

theorem run_padG (A : OnlineRule) {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) (hm : m ≤ n) :
    ∃ e, run A (padG G n) = run A G ++ e := by
  unfold run
  set l := List.ofFn (earlierNeighbors (padG G n))
  have htake : l.take m = List.ofFn (earlierNeighbors G) := by
    apply List.ext_getElem
    · simp [l]; omega
    · intro i h1 h2
      simp only [l, List.getElem_take, List.getElem_ofFn]
      simp at h2
      exact earlierNeighbors_padG G n i h2 (by omega)
  rw [← List.take_append_drop m l, feed_append, htake]
  exact feed_prefix A _ _

theorem properAt_mono (t k n m : ℕ) (A : OnlineRule) (hA : ProperAt t k n A) (hm : m ≤ n) :
    ProperAt t k m A := by
  intro G hG
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    unfold run
    have : List.ofFn (earlierNeighbors G) = [] := List.ofFn_zero
    rw [this]; exact fun i hi => by simp [feed] at hi
  · have hk : 1 ≤ k := by
      obtain ⟨C⟩ := hG
      have := (C ⟨0, h0⟩).isLt; omega
    obtain ⟨e, he⟩ := run_padG A G n hm
    have := hA (padG G n) (padG_colorable G hk hG)
    rw [he] at this
    exact legal_prefix this

theorem legalRule_properOn (t k : ℕ) (A : OnlineRule) (hA : LegalRule t A) : ProperOn t k A := by
  intro n G _
  unfold run
  apply feed_legal t A hA [] _ (fun i hi => by simp at hi)
  intro j hj
  simp only [List.getElem_ofFn, List.length_nil, Nat.zero_add]
  exact earlierNeighbors_subset G _

theorem play_consistent (A : OnlineRule) (S : Construction) (h : History) :
    ∃ e, play A S h = h ++ e ∧ ∀ i, h.length ≤ i → i < (play A S h).length →
      colorsAt (play A S h) i = A ((play A S h).take i) (neighborsAt (play A S h) i) := by
  induction S generalizing h with
  | stop => exact ⟨[], by simp [play], fun i h1 h2 => by simp [play] at h2; omega⟩
  | present s next ih =>
    obtain ⟨e, he, hc⟩ := ih (A h s) (h ++ [(s, A h s)])
    have hp : play A (.present s next) h = play A (next (A h s)) (h ++ [(s, A h s)]) := rfl
    refine ⟨[(s, A h s)] ++ e, by rw [hp, he]; simp, ?_⟩
    intro i h1 h2
    rw [hp] at h2 ⊢
    rcases Nat.lt_or_ge i (h.length + 1) with h3 | h3
    · have : i = h.length := by omega
      subst this
      have hl : h.length < (h ++ [(s, A h s)]).length := by simp
      rw [he, colorsAt_append_lt _ _ _ hl, neighborsAt_append_lt _ _ _ hl,
        take_append_le _ _ _ hl.le, colorsAt_append_self, neighborsAt_append_self,
        take_length_append]
    · exact hc i (by simp; omega) h2

def Ext (t : ℕ) (h h' : History) : Prop :=
  ∃ e, h' = h ++ e ∧ ∀ i, h.length ≤ i → i < h'.length →
    neighborsAt h' i ⊆ Finset.range i ∧ LegalResponse t (h'.take i) (neighborsAt h' i) (colorsAt h' i)

theorem Ext.refl (t : ℕ) (h : History) : Ext t h h := ⟨[], by simp, fun i h1 h2 => by omega⟩

theorem Ext.trans {t : ℕ} {h1 h2 h3 : History} (a : Ext t h1 h2) (b : Ext t h2 h3) : Ext t h1 h3 := by
  obtain ⟨e1, rfl, ha⟩ := a
  obtain ⟨e2, rfl, hb⟩ := b
  refine ⟨e1 ++ e2, by simp, ?_⟩
  intro i hi1 hi3
  rcases Nat.lt_or_ge i (h1 ++ e1).length with h2 | h2
  · rw [neighborsAt_append_lt _ _ _ h2, colorsAt_append_lt _ _ _ h2, take_append_le _ _ _ h2.le]
    exact ha i hi1 h2
  · exact hb i h2 hi3

theorem Ext.legal {t : ℕ} {h h' : History} (a : Ext t h h') (hl : LegalHistory t h) :
    LegalHistory t h' := by
  obtain ⟨e, rfl, ha⟩ := a
  intro i hi
  rcases Nat.lt_or_ge i h.length with h2 | h2
  · rw [neighborsAt_append_lt _ _ _ h2, colorsAt_append_lt _ _ _ h2, take_append_le _ _ _ h2.le]
    exact hl i h2
  · exact ha i h2 hi

theorem Ext.snoc {t : ℕ} {h : History} {s x : Finset ℕ} (hs : s ⊆ Finset.range h.length)
    (hx : LegalResponse t h s x) : Ext t h (h ++ [(s, x)]) := by
  refine ⟨[(s, x)], rfl, ?_⟩
  intro i h1 h2
  simp at h2
  have : i = h.length := by omega
  subst this
  rw [neighborsAt_append_self, colorsAt_append_self, take_length_append]
  exact ⟨hs, hx⟩

theorem legal_nil (t : ℕ) : LegalHistory t [] := fun i hi => by simp at hi

theorem AllOutcomes_mono {t : ℕ} {S : Construction} {h : History} {P Q : History → Prop}
    (hS : AllOutcomes t S h P) (hPQ : ∀ h', Ext t h h' → P h' → Q h') : AllOutcomes t S h Q := by
  induction S generalizing h with
  | stop => exact hPQ h (Ext.refl t h) hS
  | present s next ih =>
    refine ⟨hS.1, fun x hx => ih x (hS.2 x hx) (fun h' he hp => hPQ h' ?_ hp)⟩
    exact (Ext.snoc hS.1 hx).trans he

theorem AllOutcomes_ext {t : ℕ} {S : Construction} {h : History} {P : History → Prop}
    (hS : AllOutcomes t S h P) : AllOutcomes t S h (fun h' => P h' ∧ Ext t h h') :=
  AllOutcomes_mono hS (fun h' he hp => ⟨hp, he⟩)

theorem AllOutcomes_and {t : ℕ} {S : Construction} {h : History} {P Q : History → Prop}
    (hP : AllOutcomes t S h P) (hQ : AllOutcomes t S h Q) :
    AllOutcomes t S h (fun h' => P h' ∧ Q h') := by
  induction S generalizing h with
  | stop => exact ⟨hP, hQ⟩
  | present s next ih => exact ⟨hP.1, fun x hx => ih x (hP.2 x hx) (hQ.2 x hx)⟩

theorem AllOutcomes_exists {t : ℕ} {S : Construction} {h : History} {P : History → Prop}
    (hS : AllOutcomes t S h P) : ∃ h', Ext t h h' ∧ P h' := by
  induction S generalizing h with
  | stop => exact ⟨h, Ext.refl t h, hS⟩
  | present s next ih =>
    obtain ⟨h', he, hp⟩ := ih (fresh t h) (hS.2 _ (fresh_legal t h s))
    exact ⟨h', (Ext.snoc hS.1 (fresh_legal t h s)).trans he, hp⟩

noncomputable def pathRule (t : ℕ) (hp : History) : OnlineRule := by
  classical
  exact fun h' s' => if h'.length < hp.length ∧ h' = hp.take h'.length ∧
    s' = neighborsAt hp h'.length then colorsAt hp h'.length else fresh t h'

theorem pathRule_legal (t : ℕ) (hp : History) (hl : LegalHistory t hp) :
    LegalRule t (pathRule t hp) := by
  intro h' s'
  unfold pathRule
  split_ifs with hc
  · obtain ⟨h1, h2, h3⟩ := hc
    have := (hl _ h1).2
    rw [← h2, ← h3] at this
    exact this
  · exact fresh_legal t h' s'

theorem pathRule_consistent (t : ℕ) (hp : History) (hl : LegalHistory t hp) :
    Consistent (pathRule t hp) hp := by
  intro i hi
  refine ⟨(hl i hi).1, ?_⟩
  unfold pathRule
  have hlen : (hp.take i).length = i := by simp; omega
  rw [if_pos ⟨by omega, by rw [hlen], by rw [hlen]⟩, hlen]

theorem consistent_of_snoc {A : OnlineRule} {h : History} {s x : Finset ℕ}
    (hc : Consistent A (h ++ [(s, x)])) : Consistent A h ∧ A h s = x := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have hi' : i < (h ++ [(s, x)]).length := by simp; omega
    have := hc i hi'
    rwa [neighborsAt_append_lt _ _ _ hi, colorsAt_append_lt _ _ _ hi,
      take_append_le _ _ _ hi.le] at this
  · have := (hc h.length (by simp)).2
    rw [neighborsAt_append_self, colorsAt_append_self, take_length_append] at this
    exact this.symm

theorem consistent_snoc {A : OnlineRule} {h : History} {s : Finset ℕ}
    (hc : Consistent A h) (hs : s ⊆ Finset.range h.length) :
    Consistent A (h ++ [(s, A h s)]) := by
  intro i hi
  simp at hi
  rcases Nat.lt_or_ge i h.length with h1 | h1
  · rw [neighborsAt_append_lt _ _ _ h1, colorsAt_append_lt _ _ _ h1, take_append_le _ _ _ h1.le]
    exact hc i h1
  · have : i = h.length := by omega
    subst this
    rw [neighborsAt_append_self, colorsAt_append_self, take_length_append]
    exact ⟨hs, rfl⟩

theorem AO_of_forces_aux {t K : ℕ} (S : Construction) (h : History) {P : History → Prop}
    (hS : AllOutcomes t S h P) (hl : LegalHistory t h)
    (hF : ∀ A, LegalRule t A → Consistent A h → K ≤ colorCount (play A S h)) :
    AllOutcomes t S h (fun h' => P h' ∧ K ≤ colorCount h') := by
  induction S generalizing h with
  | stop =>
    exact ⟨hS, hF _ (pathRule_legal t h hl) (pathRule_consistent t h hl)⟩
  | present s next ih =>
    refine ⟨hS.1, fun x hx => ih x _ (hS.2 x hx) (legal_snoc hl hS.1 hx) ?_⟩
    intro A hA hc
    obtain ⟨hc1, hc2⟩ := consistent_of_snoc hc
    have := hF A hA hc1
    have hp : play A (.present s next) h = play A (next (A h s)) (h ++ [(s, A h s)]) := rfl
    rw [hp, hc2] at this
    exact this

theorem AO_of_forces {t k K : ℕ} {S : Construction} {P : History → Prop} (hF : Forces t k K S)
    (hS : AllOutcomes t S [] P) :
    AllOutcomes t S [] (fun h => P h ∧ K ≤ colorCount h) :=
  AO_of_forces_aux S [] hS (legal_nil t)
    (fun A hA _ => hF A (legalRule_properOn t k A hA))

theorem play_of_AO_aux {t k : ℕ} {A : OnlineRule} {Φ : History → Prop}
    (hΦ : ∀ h', Φ h' → (historyGraph h').Colorable k ∧ ProperAt t k h'.length A) :
    ∀ (S : Construction) (h : History), Consistent A h → AllOutcomes t S h Φ →
      Φ (play A S h) ∧ Consistent A (play A S h) := by
  intro S
  induction S with
  | stop => intro h hc hS; exact ⟨hS, hc⟩
  | present s next ih =>
    intro h hc hS
    have hp : play A (.present s next) h = play A (next (A h s)) (h ++ [(s, A h s)]) := rfl
    rw [hp]
    have hx : LegalResponse t h s (A h s) := by
      obtain ⟨hf, ⟨e, rfl, _⟩, hΦf⟩ :
          ∃ hf, Ext t (h ++ [(s, fresh t h)]) hf ∧ Φ hf :=
        AllOutcomes_exists (hS.2 _ (fresh_legal t h s))
      obtain ⟨hcol, hprop⟩ := hΦ _ hΦf
      have hc0 := prefix_colorable _ _ _ hcol
      have hc1 : (historyGraph (h ++ [(s, A h s)])).Colorable k := by
        refine colorable_congr _ _ _ (by simp) (fun i => ?_) hc0
        rcases Nat.lt_or_ge i h.length with h1 | h1
        · rw [neighborsAt_append_lt _ _ _ h1, neighborsAt_append_lt _ _ _ h1]
        · rcases Nat.lt_or_ge h.length i with h2 | h2
          · rw [neighborsAt_of_ge _ _ (by simp; omega), neighborsAt_of_ge _ _ (by simp; omega)]
          · have : i = h.length := by omega
            subst this; rw [neighborsAt_append_self, neighborsAt_append_self]
      have hprop' := properAt_mono t k _ (h ++ [(s, A h s)]).length A hprop (by simp)
      have hcons := consistent_snoc hc hS.1
      have := hprop' _ hc1
      rw [run_historyGraph A _ hcons] at this
      have := (this h.length (by simp)).2
      rwa [neighborsAt_append_self, colorsAt_append_self, take_length_append] at this
    exact ih _ _ (consistent_snoc hc hS.1) (hS.2 _ hx)

theorem play_of_AO {t k n : ℕ} {S : Construction} {P : History → Prop} {A : OnlineRule}
    (hS : AllOutcomes t S [] (fun h => (historyGraph h).Colorable k ∧ h.length ≤ n ∧ P h))
    (hA : ProperAt t k n A) :
    P (play A S []) ∧ (historyGraph (play A S [])).Colorable k ∧ (play A S []).length ≤ n ∧
      Consistent A (play A S []) := by
  have := play_of_AO_aux (t := t) (k := k) (A := A)
    (Φ := fun h => (historyGraph h).Colorable k ∧ h.length ≤ n ∧ P h)
    (fun h' hh => ⟨hh.1, properAt_mono t k n _ A hA hh.2.1⟩) S [] (fun i hi => by simp at hi) hS
  exact ⟨this.1.2.2, this.1.1, this.1.2.1, this.2⟩

theorem forces_of_AO {t k K : ℕ} {S : Construction}
    (hS : AllOutcomes t S [] (fun h => (historyGraph h).Colorable k ∧ K ≤ colorCount h)) :
    Forces t k K S := by
  intro A hA
  exact (play_of_AO_aux (t := t) (k := k) (A := A)
    (Φ := fun h => (historyGraph h).Colorable k ∧ K ≤ colorCount h)
    (fun h' hh => ⟨hh.1, hA h'.length⟩) S [] (fun i hi => by simp at hi) hS).1.2

inductive Prog (α : Type) where
  | ret : α → Prog α
  | pres : Finset ℕ → (Finset ℕ → Prog α) → Prog α
  | get : (History → Prog α) → Prog α

def Prog.bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .pres s k, f => .pres s (fun x => (k x).bind f)
  | .get k, f => .get (fun h => (k h).bind f)

def Prog.toC {α : Type} : Prog α → History → (α → History → Construction) → Construction
  | .ret a, h, c => c a h
  | .pres s k, h, c => .present s (fun x => (k x).toC (h ++ [(s, x)]) c)
  | .get k, h, c => (k h).toC h c

def Prog.AO {α : Type} (t : ℕ) : Prog α → History → (α → History → Prop) → Prop
  | .ret a, h, P => P a h
  | .pres s k, h, P => s ⊆ Finset.range h.length ∧
      ∀ x, LegalResponse t h s x → (k x).AO t (h ++ [(s, x)]) P
  | .get k, h, P => (k h).AO t h P

theorem Prog.AO_toC {α : Type} {t : ℕ} (p : Prog α) (h : History)
    (c : α → History → Construction) (P : History → Prop) :
    AllOutcomes t (p.toC h c) h P ↔ p.AO t h (fun a h' => AllOutcomes t (c a h') h' P) := by
  induction p generalizing h with
  | ret a => rfl
  | pres s k ih =>
    simp only [Prog.toC, Prog.AO, AllOutcomes]
    exact and_congr_right (fun _ => forall_congr' (fun x => imp_congr_right (fun _ => ih x _)))
  | get k ih => exact ih h h

theorem Prog.AO_bind {α β : Type} {t : ℕ} (p : Prog α) (f : α → Prog β) (h : History)
    (P : β → History → Prop) :
    (p.bind f).AO t h P ↔ p.AO t h (fun a h' => (f a).AO t h' P) := by
  induction p generalizing h with
  | ret a => rfl
  | pres s k ih =>
    simp only [Prog.bind, Prog.AO]
    exact and_congr_right (fun _ => forall_congr' (fun x => imp_congr_right (fun _ => ih x _)))
  | get k ih => exact ih h h

theorem Prog.AO_mono {α : Type} {t : ℕ} {p : Prog α} {h : History} {P Q : α → History → Prop}
    (hp : p.AO t h P) (hPQ : ∀ a h', Ext t h h' → P a h' → Q a h') : p.AO t h Q := by
  induction p generalizing h with
  | ret a => exact hPQ a h (Ext.refl t h) hp
  | pres s k ih =>
    refine ⟨hp.1, fun x hx => ih x (hp.2 x hx) (fun a h' he hpa => hPQ a h' ?_ hpa)⟩
    exact (Ext.snoc hp.1 hx).trans he
  | get k ih => exact ih h hp hPQ

theorem Prog.AO_and {α : Type} {t : ℕ} {p : Prog α} {h : History} {P Q : α → History → Prop}
    (hp : p.AO t h P) (hq : p.AO t h Q) : p.AO t h (fun a h' => P a h' ∧ Q a h') := by
  induction p generalizing h with
  | ret a => exact ⟨hp, hq⟩
  | pres s k ih => exact ⟨hp.1, fun x hx => ih x (hp.2 x hx) (hq.2 x hx)⟩
  | get k ih => exact ih h hp hq

end OTCX
end OnlineThreeColorBounds.LowerBound

set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

def colsOf (h : History) (S : Finset ℕ) : Finset ℕ := S.biUnion (colorsAt h)

def ampSize (j : ℕ) : ℕ := 2 ^ (j + 1) - 1

def amp (E : Finset ℕ) : ℕ → Prog (Finset ℕ × Finset ℕ)
  | 0 => .get (fun h => .pres E (fun _ => .ret ({h.length}, ∅)))
  | j + 1 => (amp E j).bind (fun p1 => (amp E j).bind (fun p2 => .get (fun h =>
      .pres (E ∪ p1.1) (fun _ => .get (fun h' =>
        if (colsOf h' (p2.1 ∪ {h.length})).card ≤ (colsOf h' (p1.1 ∪ p2.1)).card
        then .ret (p1.1 ∪ p2.1, p1.2 ∪ p2.2 ∪ {h.length})
        else .ret (p2.1 ∪ {h.length} ∪ p1.2, p2.2 ∪ p1.1))))))

structure AmpSpec (t : ℕ) (E : Finset ℕ) (j : ℕ) (h : History) (io : Finset ℕ × Finset ℕ)
    (h' : History) : Prop where
  len : h'.length = h.length + ampSize j
  cover : io.1 ∪ io.2 = Finset.Ico h.length h'.length
  disj : Disjoint io.1 io.2
  nbr : ∀ y ∈ Finset.Ico h.length h'.length, ∃ T : Finset ℕ, neighborsAt h' y = E ∪ T ∧
    T ⊆ Finset.Ico h.length y ∧ ∀ x ∈ T, (x ∈ io.1 ↔ y ∈ io.2)
  cols : t + j * ((t + 1) / 2) ≤ (colsOf h' io.1).card

structure Par where
  t : ℕ
  q : ℕ
  K : ℕ
  D : ℕ
  j : ℕ

def Par.B (P : Par) : ℕ := ampSize P.j

def Par.R (P : Par) : ℕ := P.K * P.q * P.D

def Par.W (P : Par) : ℕ := P.R * P.B

structure SimSt where
  cn : ℕ → ℕ → Finset ℕ
  sd : ℕ → Bool

noncomputable def colIdx (hq : History) (w : ℕ) : ℕ :=
  ((Finset.range hq.length).filter (fun u => w ∈ neighborsAt hq u)).card

noncomputable def extSet (hq : History) (st : SimSt) (s : Finset ℕ) : Finset ℕ :=
  s.biUnion (fun w => st.cn w (colIdx hq w))

def copies (j : ℕ) (E : Finset ℕ) : ℕ → Prog (List (Finset ℕ × Finset ℕ))
  | 0 => .ret []
  | k + 1 => (copies j E k).bind (fun L => (amp E j).bind (fun io => .ret (L ++ [io])))

def unionFst (L : List (Finset ℕ × Finset ℕ)) : Finset ℕ := L.foldr (fun p acc => p.1 ∪ acc) ∅

def GoodSel (P : Par) (m : ℕ) (h : History) (col : Finset ℕ) (sel : ℕ → ℕ → ℕ) : Prop :=
  col.card = P.q ∧
  (∀ i ∈ col, ∀ c < P.D, m ≤ sel i c ∧ sel i c < m + P.W ∧ i ∈ colorsAt h (sel i c)) ∧
  (∀ i ∈ col, ∀ i' ∈ col, ∀ c < P.D, ∀ c' < P.D, sel i c / P.B = sel i' c' / P.B →
    i = i' ∧ c = c')

noncomputable def newSt (P : Par) (st : SimSt) (v m : ℕ) (L : List (Finset ℕ × Finset ℕ))
    (sel : Option (Finset ℕ × (ℕ → ℕ → ℕ))) : SimSt where
  cn := fun w c => if w = v then
      (match sel with
       | some (col, f) => if c < P.D then col.image (fun i => f i c) else ∅
       | none => ∅)
    else st.cn w c
  sd := fun u => if m ≤ u then decide (u ∈ unionFst L) else st.sd u

noncomputable def block (P : Par) (hq : History) (st : SimSt) (s : Finset ℕ) :
    Prog (Option (Finset ℕ) × SimSt) :=
  haveI := Classical.propDecidable
  .get (fun h0 => (copies P.j (extSet hq st s) P.R).bind (fun L => .get (fun h1 =>
    if hs : ∃ col sel, GoodSel P h0.length h1 col sel then
      .ret (some hs.choose, newSt P st hq.length h0.length L (some (hs.choose, hs.choose_spec.choose)))
    else .ret (none, newSt P st hq.length h0.length L none))))

noncomputable def sim (P : Par) : Construction → History → SimSt → History → Construction
  | .stop, _, _, _ => .stop
  | .present s next, hq, st, ht => (block P hq st s).toC ht (fun r ht' => match r.1 with
      | none => .stop
      | some col => sim P (next col) (hq ++ [(s, col)]) r.2 ht')

def initSt : SimSt := ⟨fun _ _ => ∅, fun _ => false⟩

structure InvG (P : Par) (hq ht : History) (st : SimSt) : Prop where
  len : ht.length = hq.length * P.W
  qnbr : ∀ v < hq.length, neighborsAt hq v ⊆ Finset.range v
  edge : ∀ y < ht.length, ∀ x ∈ neighborsAt ht y, x < y ∧
    ((x / P.B = y / P.B ∧ st.sd x ≠ st.sd y) ∨
     (x / P.W ∈ neighborsAt hq (y / P.W) ∧
      x ∈ st.cn (x / P.W) (colIdx (hq.take (y / P.W)) (x / P.W))))
  cn_sub : ∀ w c, ∀ u ∈ st.cn w c, u / P.W = w ∧ c < P.D
  cn_inj : ∀ w c c' u u', u ∈ st.cn w c → u' ∈ st.cn w c' → u / P.B = u' / P.B →
    c = c' ∧ u = u'

structure Inv (P : Par) (hq ht : History) (st : SimSt) : Prop where
  g : InvG P hq ht st
  col : ∀ w < hq.length, ∀ c < P.D, colorsAt hq w ⊆ (st.cn w c).biUnion (colorsAt ht)
  legq : LegalHistory P.q hq
  legt : LegalHistory P.t ht

structure ParOK (P : Par) : Prop where
  t_pos : 1 ≤ P.t
  q_pos : 1 ≤ P.q
  K_pos : 1 ≤ P.K
  D_pos : 1 ≤ P.D
  enough : P.q ≤ P.t + P.j * ((P.t + 1) / 2)

end OTCX
end OnlineThreeColorBounds.LowerBound

set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

theorem amp_aux_set (P Q X : Finset ℕ) (a t : ℕ) (hP : a ≤ P.card) (hQ : a ≤ Q.card)
    (hX : X.card = t) (hXP : Disjoint X P) :
    a + (t + 1) / 2 ≤ max (P ∪ Q).card (Q ∪ X).card := by
  have h1 := Finset.card_sdiff_add_card Q P
  have h2 := Finset.card_union_add_card_inter Q X
  have h3 : Q ∩ X ⊆ Q \ P := by
    intro y hy
    rw [Finset.mem_inter] at hy
    rw [Finset.mem_sdiff]
    exact ⟨hy.1, fun hp => Finset.disjoint_left.1 hXP hy.2 hp⟩
  have h4 := Finset.card_le_card h3
  rw [Finset.union_comm Q P] at h1
  rcases le_total (P ∪ Q).card (Q ∪ X).card with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem amp_aux_colsOf_append (h e : History) (S : Finset ℕ) (hS : ∀ i ∈ S, i < h.length) :
    colsOf (h ++ e) S = colsOf h S := by
  unfold colsOf
  exact Finset.biUnion_congr rfl (fun i hi => colorsAt_append_lt h e i (hS i hi))

theorem amp_aux_colsOf_union (h : History) (S T : Finset ℕ) :
    colsOf h (S ∪ T) = colsOf h S ∪ colsOf h T := by
  unfold colsOf; exact Finset.union_biUnion

theorem amp_aux_colsOf_single (h : History) (i : ℕ) : colsOf h {i} = colorsAt h i := by
  unfold colsOf; simp

theorem amp_aux_colsOf_mono (h : History) (S T : Finset ℕ) (hST : S ⊆ T) :
    colsOf h S ⊆ colsOf h T := by
  unfold colsOf; exact Finset.biUnion_subset_biUnion_of_subset_left _ hST

theorem amp_aux_ampSize_succ (j : ℕ) : ampSize (j + 1) = 2 * ampSize j + 1 := by
  unfold ampSize
  have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  rw [pow_succ]; omega

theorem amp_aux_mem_cover {I O : Finset ℕ} {a b : ℕ} (hc : I ∪ O = Finset.Ico a b) {x : ℕ}
    (hx : x ∈ I ∨ x ∈ O) : a ≤ x ∧ x < b := by
  have : x ∈ I ∪ O := Finset.mem_union.2 hx
  rw [hc, Finset.mem_Ico] at this; exact this

theorem amp_spec (t : ℕ) (E : Finset ℕ) (j : ℕ) (h : History) (hE : E ⊆ Finset.range h.length) :
    (amp E j).AO t h (fun io h' => AmpSpec t E j h io h') := by
  induction j generalizing h with
  | zero =>
    show E ⊆ Finset.range h.length ∧ ∀ x, LegalResponse t h E x → _
    refine ⟨hE, fun x hx => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [ampSize]
    · ext y; simp
    · simp
    · intro y hy
      simp only [List.length_append, List.length_singleton, Finset.mem_Ico] at hy
      have : y = h.length := by omega
      subst this
      refine ⟨∅, ?_, Finset.empty_subset _, by simp⟩
      rw [neighborsAt_append_self]; simp
    · simp only [amp_aux_colsOf_single, colorsAt_append_self, hx.1]; simp
  | succ j ih =>
    show ((amp E j).bind _).AO t h _
    rw [Prog.AO_bind]
    refine Prog.AO_mono (ih h hE) ?_
    rintro ⟨I1, O1⟩ h1 ⟨e1, rfl, -⟩ sp1
    rw [Prog.AO_bind]
    have hE1 : E ⊆ Finset.range (h ++ e1).length := by
      intro y hy; have := Finset.mem_range.1 (hE hy); simp; omega
    refine Prog.AO_mono (ih (h ++ e1) hE1) ?_
    rintro ⟨I2, O2⟩ h2 ⟨e2, rfl, -⟩ sp2
    set H1 := h ++ e1 with hH1
    set H2 := H1 ++ e2 with hH2
    have L1 := sp1.len
    have L2 := sp2.len
    have hI1 : ∀ y ∈ I1, h.length ≤ y ∧ y < H1.length :=
      fun y hy => amp_aux_mem_cover sp1.cover (Or.inl hy)
    have hO1 : ∀ y ∈ O1, h.length ≤ y ∧ y < H1.length :=
      fun y hy => amp_aux_mem_cover sp1.cover (Or.inr hy)
    have hI2 : ∀ y ∈ I2, H1.length ≤ y ∧ y < H2.length :=
      fun y hy => amp_aux_mem_cover sp2.cover (Or.inl hy)
    have hO2 : ∀ y ∈ O2, H1.length ≤ y ∧ y < H2.length :=
      fun y hy => amp_aux_mem_cover sp2.cover (Or.inr hy)
    have d1 := Finset.disjoint_left.1 sp1.disj
    have d2 := Finset.disjoint_left.1 sp2.disj
    show (E ∪ I1) ⊆ Finset.range H2.length ∧ ∀ x, LegalResponse t H2 (E ∪ I1) x → _
    refine ⟨?_, fun x hx => ?_⟩
    · intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · have := Finset.mem_range.1 (hE hy); rw [Finset.mem_range]; omega
      · have := hI1 y hy; rw [Finset.mem_range]; omega
    set H3 := H2 ++ [(E ∪ I1, x)] with hH3
    have L3 : H3.length = H2.length + 1 := by simp [hH3]

    have cP : colsOf H3 I1 = colsOf H1 I1 := by
      rw [hH3, hH2, List.append_assoc, amp_aux_colsOf_append]
      exact fun i hi => (hI1 i hi).2
    have cQ : colsOf H3 I2 = colsOf H2 I2 := by
      rw [hH3, amp_aux_colsOf_append]
      exact fun i hi => (hI2 i hi).2
    have cX : colorsAt H3 H2.length = x := colorsAt_append_self _ _ _
    have hXP : Disjoint x (colsOf H3 I1) := by
      rw [Finset.disjoint_left]
      intro c hcx hcP
      unfold colsOf at hcP
      obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.1 hcP
      have hlt := (hI1 i hi).2
      have := hx.2 i (Finset.mem_union_right _ hi)
      rw [hH3, hH2, List.append_assoc, colorsAt_append_lt _ _ _ hlt] at hci
      rw [hH2, colorsAt_append_lt _ _ _ hlt] at this
      exact Finset.disjoint_left.1 this hcx hci
    have key := amp_aux_set (colsOf H3 I1) (colsOf H3 I2) x (t + j * ((t + 1) / 2)) t
      (by rw [cP]; exact sp1.cols) (by rw [cQ]; exact sp2.cols) hx.1 hXP
    have eAB : colsOf H3 (I1 ∪ I2) = colsOf H3 I1 ∪ colsOf H3 I2 := amp_aux_colsOf_union _ _ _
    have eQX : colsOf H3 (I2 ∪ {H2.length}) = colsOf H3 I2 ∪ x := by
      rw [amp_aux_colsOf_union, amp_aux_colsOf_single, cX]
    have hsz : t + (j + 1) * ((t + 1) / 2) = t + j * ((t + 1) / 2) + (t + 1) / 2 := by ring

    have nb1 : ∀ y, y < H1.length → neighborsAt H3 y = neighborsAt H1 y := by
      intro y hy
      rw [hH3, hH2, List.append_assoc, neighborsAt_append_lt _ _ _ hy]
    have nb2 : ∀ y, y < H2.length → neighborsAt H3 y = neighborsAt H2 y := by
      intro y hy
      rw [hH3, neighborsAt_append_lt _ _ _ hy]
    have nb3 : neighborsAt H3 H2.length = E ∪ I1 := neighborsAt_append_self _ _ _
    show (if (colsOf H3 (I2 ∪ {H2.length})).card ≤ (colsOf H3 (I1 ∪ I2)).card
        then Prog.ret (I1 ∪ I2, O1 ∪ O2 ∪ {H2.length})
        else Prog.ret (I2 ∪ {H2.length} ∪ O1, O2 ∪ I1)).AO t H3 _
    split_ifs with hif
    ·
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [L3, L2, L1, amp_aux_ampSize_succ]; ring
      · ext y
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        constructor
        · rintro ((h' | h') | (h' | h') | h')
          · have := hI1 y h'; omega
          · have := hI2 y h'; omega
          · have := hO1 y h'; omega
          · have := hO2 y h'; omega
          · omega
        · intro hy
          rcases lt_or_ge y H1.length with h5 | h5
          · have : y ∈ I1 ∪ O1 := by rw [sp1.cover, Finset.mem_Ico]; omega
            rcases Finset.mem_union.1 this with h' | h' <;> tauto
          · rcases lt_or_ge y H2.length with h6 | h6
            · have : y ∈ I2 ∪ O2 := by rw [sp2.cover, Finset.mem_Ico]; omega
              rcases Finset.mem_union.1 this with h' | h' <;> tauto
            · right; right; omega
      · rw [Finset.disjoint_left]
        intro y hy hy'
        simp only [Finset.mem_union, Finset.mem_singleton] at hy hy'
        rcases hy with h' | h'
        · rcases hy' with (h'' | h'') | h''
          · exact d1 h' h''
          · have := hI1 y h'; have := hO2 y h''; omega
          · have := hI1 y h'; omega
        · rcases hy' with (h'' | h'') | h''
          · have := hI2 y h'; have := hO1 y h''; omega
          · exact d2 h' h''
          · have := hI2 y h'; omega
      · intro y hy
        rw [Finset.mem_Ico] at hy
        rcases lt_or_ge y H1.length with h5 | h5
        · obtain ⟨T, hT, hTs, hTx⟩ := sp1.nbr y (by rw [Finset.mem_Ico]; omega)
          refine ⟨T, by rw [nb1 y h5]; exact hT, hTs.trans (Finset.Ico_subset_Ico le_rfl le_rfl), ?_⟩
          intro z hz
          have hz' := Finset.mem_Ico.1 (hTs hz)
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (h' | h')
            · exact Or.inl (Or.inl ((hTx z hz).1 h'))
            · have := hI2 z h'; omega
          · rintro ((h' | h') | h')
            · exact Or.inl ((hTx z hz).2 h')
            · have := hO2 y h'; omega
            · omega
        rcases lt_or_ge y H2.length with h6 | h6
        · obtain ⟨T, hT, hTs, hTx⟩ := sp2.nbr y (by rw [Finset.mem_Ico]; omega)
          refine ⟨T, by rw [nb2 y h6]; exact hT, ?_, ?_⟩
          · intro z hz; have := Finset.mem_Ico.1 (hTs hz); rw [Finset.mem_Ico]; omega
          intro z hz
          have hz' := Finset.mem_Ico.1 (hTs hz)
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (h' | h')
            · have := hI1 z h'; omega
            · exact Or.inl (Or.inr ((hTx z hz).1 h'))
          · rintro ((h' | h') | h')
            · have := hO1 y h'; omega
            · exact Or.inr ((hTx z hz).2 h')
            · omega
        · have hy3 : y = H2.length := by omega
          subst hy3
          refine ⟨I1, nb3, ?_, ?_⟩
          · intro z hz; have := hI1 z hz; rw [Finset.mem_Ico]; omega
          · intro z hz; simp [hz]
      · rw [hsz, eAB]
        rw [eAB, eQX] at hif
        rw [max_eq_left hif] at key; exact key
    ·
      push Not at hif
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [L3, L2, L1, amp_aux_ampSize_succ]; ring
      · ext y
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        constructor
        · rintro (((h' | h') | h') | (h' | h'))
          · have := hI2 y h'; omega
          · omega
          · have := hO1 y h'; omega
          · have := hO2 y h'; omega
          · have := hI1 y h'; omega
        · intro hy
          rcases lt_or_ge y H1.length with h5 | h5
          · have : y ∈ I1 ∪ O1 := by rw [sp1.cover, Finset.mem_Ico]; omega
            rcases Finset.mem_union.1 this with h' | h' <;> tauto
          · rcases lt_or_ge y H2.length with h6 | h6
            · have : y ∈ I2 ∪ O2 := by rw [sp2.cover, Finset.mem_Ico]; omega
              rcases Finset.mem_union.1 this with h' | h' <;> tauto
            · left; left; right; omega
      · rw [Finset.disjoint_left]
        intro y hy hy'
        simp only [Finset.mem_union, Finset.mem_singleton] at hy hy'
        rcases hy with (h' | h') | h'
        · rcases hy' with h'' | h''
          · exact d2 h' h''
          · have := hI2 y h'; have := hI1 y h''; omega
        · rcases hy' with h'' | h''
          · have := hO2 y h''; omega
          · have := hI1 y h''; omega
        · rcases hy' with h'' | h''
          · have := hO1 y h'; have := hO2 y h''; omega
          · exact d1 h'' h'
      · intro y hy
        rw [Finset.mem_Ico] at hy
        rcases lt_or_ge y H1.length with h5 | h5
        · obtain ⟨T, hT, hTs, hTx⟩ := sp1.nbr y (by rw [Finset.mem_Ico]; omega)
          refine ⟨T, by rw [nb1 y h5]; exact hT, hTs.trans (Finset.Ico_subset_Ico le_rfl le_rfl), ?_⟩
          intro z hz
          have hz' := Finset.mem_Ico.1 (hTs hz)
          have hyIO : y ∈ I1 ∪ O1 := by rw [sp1.cover, Finset.mem_Ico]; omega
          have hzIO : z ∈ I1 ∪ O1 := by rw [sp1.cover, Finset.mem_Ico]; omega
          have hx' := hTx z hz
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ((h' | h') | h')
            · have := hI2 z h'; omega
            · omega
            · right
              rcases Finset.mem_union.1 hyIO with h'' | h''
              · exact h''
              · exact absurd (hx'.2 h'') (fun hh => d1 hh h')
          · rintro (h' | h')
            · have := hO2 y h'; omega
            · rcases Finset.mem_union.1 hzIO with h'' | h''
              · exact absurd (hx'.1 h'') (fun hh => d1 h' hh)
              · exact Or.inr h''
        rcases lt_or_ge y H2.length with h6 | h6
        · obtain ⟨T, hT, hTs, hTx⟩ := sp2.nbr y (by rw [Finset.mem_Ico]; omega)
          refine ⟨T, by rw [nb2 y h6]; exact hT, ?_, ?_⟩
          · intro z hz; have := Finset.mem_Ico.1 (hTs hz); rw [Finset.mem_Ico]; omega
          intro z hz
          have hz' := Finset.mem_Ico.1 (hTs hz)
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ((h' | h') | h')
            · exact Or.inl ((hTx z hz).1 h')
            · omega
            · have := hO1 z h'; omega
          · rintro (h' | h')
            · exact Or.inl (Or.inl ((hTx z hz).2 h'))
            · have := hI1 y h'; omega
        · have hy3 : y = H2.length := by omega
          subst hy3
          refine ⟨I1, nb3, ?_, ?_⟩
          · intro z hz; have := hI1 z hz; rw [Finset.mem_Ico]; omega
          · intro z hz
            have hz1 := hI1 z hz
            simp only [Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ((h' | h') | h')
              · have := hI2 z h'; omega
              · omega
              · exact absurd h' (d1 hz)
            · rintro (h' | h')
              · have := hO2 _ h'; omega
              · have := hI1 _ h'; omega
      · rw [hsz]
        rw [eAB, eQX] at hif
        rw [max_eq_right hif.le] at key
        refine key.trans (Finset.card_le_card ?_)
        rw [← eQX]
        apply amp_aux_colsOf_mono
        intro z hz
        simp only [Finset.mem_union, Finset.mem_singleton] at hz ⊢
        tauto

end OTCX
end OnlineThreeColorBounds.LowerBound

set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

theorem m24_count (K q : ℕ) (U : Finset ℕ) (hU : U.card < K) (col : ℕ → Finset ℕ)
    (hcol : ∀ i < K, col i ⊆ U ∧ 2 * q ≤ (col i).card) :
    ∃ Big : Finset ℕ, 2 * q ≤ Big.card ∧
      ∀ c ∈ Big, ∃ a b : Fin K, a ≠ b ∧ c ∈ col a ∧ c ∈ col b := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ c, m c = ((Finset.range K).filter (fun i => c ∈ col i)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Big, hBig⟩ : ∃ Big : Finset ℕ, Big = U.filter (fun c => 2 ≤ m c) := ⟨_, rfl⟩
  refine ⟨Big, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.range K) (t := U) (r := fun i c => c ∈ col i)
    have hA : ∀ i ∈ Finset.range K, (Finset.bipartiteAbove (fun i c => c ∈ col i) U i) = col i := by
      intro i hi
      have := (hcol i (Finset.mem_range.1 hi)).1
      ext c; simp only [Finset.bipartiteAbove, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨this h, h⟩⟩
    rw [Finset.sum_congr rfl (fun i hi => congrArg Finset.card (hA i hi))] at hdc
    have hlow : K * (2 * q) ≤ ∑ i ∈ Finset.range K, (col i).card := by
      have := Finset.card_nsmul_le_sum (Finset.range K) (fun i => (col i).card) (2 * q)
        (fun i hi => (hcol i (Finset.mem_range.1 hi)).2)
      simpa using this
    have hB : ∀ c ∈ U, (Finset.bipartiteBelow (fun i c => c ∈ col i) (Finset.range K) c).card = m c := by
      intro c _; rw [hm]; rfl
    rw [Finset.sum_congr rfl hB] at hdc
    rw [← Finset.sum_filter_add_sum_filter_not U (fun c => 2 ≤ m c), ← hBig] at hdc
    have h1 : ∑ c ∈ Big, m c ≤ Big.card * K := by
      have := Finset.sum_le_card_nsmul Big m K (fun c _ => by
        have := Finset.card_filter_le (Finset.range K) (fun i => c ∈ col i)
        rw [hm]; simpa using this)
      simpa using this
    have h2 : ∑ c ∈ U.filter (fun c => ¬ 2 ≤ m c), m c ≤ U.card := by
      have h2' : ∑ c ∈ U.filter (fun c => ¬ 2 ≤ m c), m c ≤
          ∑ c ∈ U.filter (fun c => ¬ 2 ≤ m c), 1 :=
        Finset.sum_le_sum (fun c hc => by have := (Finset.mem_filter.1 hc).2; omega)
      rw [Finset.sum_const, smul_eq_mul, mul_one] at h2'
      have h3 := Finset.card_filter_le U (fun c => ¬ 2 ≤ m c)
      omega
    have h4 : (Big.card + 1) * K ≤ 2 * q * K := Nat.mul_le_mul_right _ (by omega)
    have h5 : K * (2 * q) = 2 * q * K := by ring
    have h6 : (Big.card + 1) * K = Big.card * K + K := by ring
    omega
  · intro c hc
    rw [hBig] at hc
    have h2 : 1 < ((Finset.range K).filter (fun i => c ∈ col i)).card := by
      rw [← hm]; exact (Finset.mem_filter.1 hc).2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    exact ⟨⟨a, ha.1⟩, ⟨b, hb.1⟩, fun h => hab (Fin.ext_iff.1 h), ha.2, hb.2⟩

theorem m24_half (K : ℕ) (x y : Fin K) (hxy : x ≠ y) :
    2 * (Finset.univ.filter (fun g : Fin K → Bool => g x ≠ g y)).card = 2 ^ K := by
  classical
  let φ : (Fin K → Bool) → (Fin K → Bool) := fun g => Function.update g x (!(g x))
  have hφx : ∀ g, φ g x = !(g x) := fun g => by simp [φ]
  have hφy : ∀ g, φ g y = g y := fun g => by simp [φ, Function.update_of_ne hxy.symm]
  have hφφ : ∀ g, φ (φ g) = g := by
    intro g; funext z
    by_cases hz : z = x
    · subst hz; rw [hφx, hφx]; simp
    · simp [φ, Function.update_of_ne hz]
  have heq : (Finset.univ.filter (fun g : Fin K → Bool => g x ≠ g y)).card =
      (Finset.univ.filter (fun g : Fin K → Bool => ¬ (g x ≠ g y))).card := by
    refine Finset.card_bij' (fun g _ => φ g) (fun g _ => φ g) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hφx, hφy]; cases h1 : g x <;> cases h2 : g y <;> simp_all
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hφx, hφy]; cases h1 : g x <;> cases h2 : g y <;> simp_all
    · intro g _; exact hφφ g
    · intro g _; exact hφφ g
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin K → Bool))) (fun g => g x ≠ g y)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  omega

theorem m24_orient (K q : ℕ) (Big : Finset ℕ) (hB : 2 * q ≤ Big.card) (a b : ℕ → Fin K)
    (hab : ∀ c ∈ Big, a c ≠ b c) :
    ∃ g : Fin K → Bool, q ≤ (Big.filter (fun c => g (a c) ≠ g (b c))).card := by
  classical
  by_contra hno
  push Not at hno
  have hswap : ∑ g : Fin K → Bool, (Big.filter (fun c => g (a c) ≠ g (b c))).card =
      ∑ c ∈ Big, (Finset.univ.filter (fun g : Fin K → Bool => g (a c) ≠ g (b c))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hR : 2 * ∑ c ∈ Big, (Finset.univ.filter (fun g : Fin K → Bool => g (a c) ≠ g (b c))).card
      = Big.card * 2 ^ K := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun c hc => m24_half K (a c) (b c) (hab c hc))]
    simp
  have hL : ∑ g : Fin K → Bool, (Big.filter (fun c => g (a c) ≠ g (b c))).card <
      ∑ _g : Fin K → Bool, q :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => hno g)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul] at hL
  rw [hswap] at hL
  have : 2 * q * 2 ^ K ≤ Big.card * 2 ^ K := Nat.mul_le_mul_right _ hB
  nlinarith

structure CopyOK (t j : ℕ) (h' : History) (base : ℕ) (io : Finset ℕ × Finset ℕ) : Prop where
  cover : io.1 ∪ io.2 = Finset.Ico base (base + ampSize j)
  disj : Disjoint io.1 io.2
  nbr : ∀ y ∈ Finset.Ico base (base + ampSize j), ∀ x ∈ neighborsAt h' y,
    base ≤ x ∧ x < y ∧ (x ∈ io.1 ↔ y ∈ io.2)
  cols : t + j * ((t + 1) / 2) ≤ (colsOf h' io.1).card

theorem m24_copyOK_append {t j : ℕ} {h' : History} {base : ℕ} {io : Finset ℕ × Finset ℕ}
    (e : History) (hle : base + ampSize j ≤ h'.length) (hc : CopyOK t j h' base io) :
    CopyOK t j (h' ++ e) base io := by
  refine ⟨hc.cover, hc.disj, fun y hy x hx => ?_, ?_⟩
  · have hy' := Finset.mem_Ico.1 hy
    rw [neighborsAt_append_lt _ _ _ (by omega)] at hx
    exact hc.nbr y hy x hx
  · rw [amp_aux_colsOf_append]
    · exact hc.cols
    · intro i hi
      have : i ∈ io.1 ∪ io.2 := Finset.mem_union_left _ hi
      rw [hc.cover, Finset.mem_Ico] at this; omega

theorem m24_of_ampSpec {t j : ℕ} {h : History} {io : Finset ℕ × Finset ℕ} {h' : History}
    (sp : AmpSpec t ∅ j h io h') : CopyOK t j h' h.length io := by
  have hl := sp.len
  refine ⟨by rw [sp.cover, hl], sp.disj, fun y hy x hx => ?_, sp.cols⟩
  rw [← hl] at hy
  obtain ⟨T, hT, hTs, hTx⟩ := sp.nbr y hy
  rw [hT, Finset.empty_union] at hx
  have := Finset.mem_Ico.1 (hTs hx)
  exact ⟨this.1, this.2, hTx x hx⟩

theorem m24_copies (t j : ℕ) : ∀ (k : ℕ) (h : History), (copies j ∅ k).AO t h (fun L h' =>
    L.length = k ∧ h'.length = h.length + k * ampSize j ∧
      ∀ i < k, CopyOK t j h' (h.length + i * ampSize j) (L.getD i (∅, ∅)))
  | 0, h => by
    show [].length = 0 ∧ h.length = h.length + 0 * ampSize j ∧ _
    exact ⟨rfl, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, h => by
    show ((copies j ∅ k).bind _).AO t h _
    rw [Prog.AO_bind]
    refine Prog.AO_mono (m24_copies t j k h) ?_
    rintro L h1 ⟨e1, rfl, -⟩ ⟨hL, hlen, hok⟩
    rw [Prog.AO_bind]
    refine Prog.AO_mono (amp_spec t ∅ j (h ++ e1) (Finset.empty_subset _)) ?_
    rintro io h2 ⟨e2, rfl, -⟩ sp
    show (L ++ [io]).length = k + 1 ∧ _ ∧ _
    have hl2 := sp.len
    refine ⟨by simp [hL], by rw [hl2, hlen]; ring, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact m24_copyOK_append e2 (by rw [hlen]; nlinarith) (hok i hi)
    · rw [List.getD_append_right _ _ _ _ (by omega), hL, Nat.sub_self]
      have := m24_of_ampSpec sp
      rw [hlen] at this
      simpa using this

theorem m24_ampSize_pos (j : ℕ) : 1 ≤ ampSize j := by
  unfold ampSize
  have : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem m24_div_of_mem (j i x : ℕ) (hx : x ∈ Finset.Ico (0 + i * ampSize j) (0 + i * ampSize j + ampSize j)) :
    x / ampSize j = i := by
  have hB := m24_ampSize_pos j
  rw [Finset.mem_Ico] at hx
  apply Nat.div_eq_of_lt_le <;> nlinarith

def m24_inS (L : List (Finset ℕ × Finset ℕ)) (B : ℕ) (f : ℕ → Bool) (x : ℕ) : Prop :=
  (f (x / B) = true ∧ x ∈ (L.getD (x / B) (∅, ∅)).1) ∨
    (f (x / B) = false ∧ x ∈ (L.getD (x / B) (∅, ∅)).2)

noncomputable def m24_S (L : List (Finset ℕ × Finset ℕ)) (B : ℕ) (f : ℕ → Bool) (h' : History) :
    Finset (Fin h'.length) := by
  classical exact Finset.univ.filter (fun x : Fin h'.length => m24_inS L B f x.val)

noncomputable def m24_R (L : List (Finset ℕ × Finset ℕ)) (B : ℕ) (f : ℕ → Bool) (h' : History) :
    Finset (Fin h'.length) := by
  classical exact Finset.univ.filter (fun x : Fin h'.length => ¬ m24_inS L B f x.val)

theorem m24_mem_S (L : List (Finset ℕ × Finset ℕ)) (B : ℕ) (f : ℕ → Bool) (h' : History)
    (x : Fin h'.length) : x ∈ m24_S L B f h' ↔ m24_inS L B f x.val := by
  unfold m24_S; simp

theorem m24_mem_R (L : List (Finset ℕ × Finset ℕ)) (B : ℕ) (f : ℕ → Bool) (h' : History)
    (x : Fin h'.length) : x ∈ m24_R L B f h' ↔ ¬ m24_inS L B f x.val := by
  unfold m24_R; simp

section final
variable (t j K : ℕ) (L : List (Finset ℕ × Finset ℕ)) (h' : History)
  (hlen : h'.length = K * ampSize j)
  (hok : ∀ i < K, CopyOK t j h' (0 + i * ampSize j) (L.getD i (∅, ∅)))
include hlen hok

theorem m24_loc (x : ℕ) (hx : x < h'.length) :
    x / ampSize j < K ∧ (x ∈ (L.getD (x / ampSize j) (∅, ∅)).1 ∨
      x ∈ (L.getD (x / ampSize j) (∅, ∅)).2) := by
  have hB := m24_ampSize_pos j
  have hi : x / ampSize j < K := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hlen] at hx; exact hx
  refine ⟨hi, ?_⟩
  have hc := (hok _ hi).cover
  have : x ∈ Finset.Ico (0 + x / ampSize j * ampSize j) (0 + x / ampSize j * ampSize j + ampSize j) := by
    rw [Finset.mem_Ico]
    have := Nat.div_mul_le_self x (ampSize j)
    have := Nat.lt_div_mul_add (a := x) (show 0 < ampSize j by omega)
    constructor <;> omega
  rw [← hc] at this
  exact Finset.mem_union.1 this

theorem m24_mem_div (i x : ℕ) (hi : i < K) (hx : x ∈ (L.getD i (∅, ∅)).1 ∨ x ∈ (L.getD i (∅, ∅)).2) :
    x / ampSize j = i ∧ x < h'.length := by
  have hc := (hok i hi).cover
  have hm : x ∈ Finset.Ico (0 + i * ampSize j) (0 + i * ampSize j + ampSize j) := by
    rw [← hc]; exact Finset.mem_union.2 hx
  refine ⟨m24_div_of_mem j i x hm, ?_⟩
  rw [Finset.mem_Ico] at hm
  rw [hlen]; nlinarith

theorem m24_edge (u v : ℕ) (hv : v < h'.length) (huv : u ∈ neighborsAt h' v) :
    u / ampSize j = v / ampSize j ∧
      (u ∈ (L.getD (v / ampSize j) (∅, ∅)).1 ↔ v ∈ (L.getD (v / ampSize j) (∅, ∅)).2) := by
  obtain ⟨hi, hmem⟩ := m24_loc t j K L h' hlen hok v hv
  have hc := (hok _ hi).cover
  have hvm : v ∈ Finset.Ico (0 + v / ampSize j * ampSize j) (0 + v / ampSize j * ampSize j + ampSize j) := by
    rw [← hc]; exact Finset.mem_union.2 hmem
  obtain ⟨h1, h2, h3⟩ := (hok _ hi).nbr v hvm u huv
  refine ⟨m24_div_of_mem j _ u ?_, h3⟩
  rw [Finset.mem_Ico] at hvm ⊢; omega

theorem m24_bip (f : ℕ → Bool) :
    CoveringBipartition (historyGraph h') (m24_S L (ampSize j) f h') (m24_R L (ampSize j) f h') := by
  classical
  have key : ∀ u v : Fin h'.length, u.val ∈ neighborsAt h' v.val →
      (m24_inS L (ampSize j) f u.val ↔ ¬ m24_inS L (ampSize j) f v.val) := by
    intro u v huv
    obtain ⟨hdiv, hiff⟩ := m24_edge t j K L h' hlen hok u.val v.val v.isLt huv
    obtain ⟨hi, hmem⟩ := m24_loc t j K L h' hlen hok v.val v.isLt
    obtain ⟨_, hmemu⟩ := m24_loc t j K L h' hlen hok u.val u.isLt
    have dj := Finset.disjoint_left.1 (hok _ hi).disj
    unfold m24_inS
    rw [hdiv] at hmemu ⊢
    have hu1 := @dj u.val
    have hv1 := @dj v.val
    cases f (v.val / ampSize j) <;> simp <;> tauto
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]
    intro v hv hv'
    have hv1 := (m24_mem_S L (ampSize j) f h' v).1 (by exact_mod_cast hv)
    have hv2 := (m24_mem_R L (ampSize j) f h' v).1 (by exact_mod_cast hv')
    exact hv2 hv1
  · intro u v huv
    simp only [Finset.mem_coe, m24_mem_S, m24_mem_R]
    obtain ⟨hne, hm⟩ := huv
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · rw [min_eq_left hl.le, max_eq_right hl.le] at hm
      have := key u v hm; rcases Classical.em (m24_inS L (ampSize j) f u.val) with h | h
      · exact Or.inl ⟨h, this.1 h⟩
      · exact Or.inr ⟨h, by by_contra h2; exact h (this.2 h2)⟩
    · rw [min_eq_right hl.le, max_eq_left hl.le] at hm
      have := key v u hm; rcases Classical.em (m24_inS L (ampSize j) f u.val) with h | h
      · exact Or.inl ⟨h, fun h2 => (this.1 h2) h⟩
      · exact Or.inr ⟨h, this.2 h⟩
  · ext v; simp only [Finset.mem_union, m24_mem_S, m24_mem_R, Finset.mem_univ, iff_true]; tauto

theorem m24_twoSided (f : ℕ → Bool) (c : ℕ) (a b : ℕ) (ha : a < K) (hb : b < K) (hf : f a ≠ f b)
    (hca : c ∈ colsOf h' (L.getD a (∅, ∅)).1) (hcb : c ∈ colsOf h' (L.getD b (∅, ∅)).1) :
    c ∈ twoSidedColors h' (m24_S L (ampSize j) f h') (m24_R L (ampSize j) f h') := by
  classical
  unfold colsOf at hca hcb
  obtain ⟨x, hx, hcx⟩ := Finset.mem_biUnion.1 hca
  obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.1 hcb
  obtain ⟨hxd, hxl⟩ := m24_mem_div t j K L h' hlen hok a x ha (Or.inl hx)
  obtain ⟨hyd, hyl⟩ := m24_mem_div t j K L h' hlen hok b y hb (Or.inl hy)
  have djx := Finset.disjoint_left.1 (hok a ha).disj hx
  have djy := Finset.disjoint_left.1 (hok b hb).disj hy
  have hSx : m24_inS L (ampSize j) f x ↔ f a = true := by
    unfold m24_inS; rw [hxd]; constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact h
      · exact absurd h djx
    · intro h; exact Or.inl ⟨h, hx⟩
  have hSy : m24_inS L (ampSize j) f y ↔ f b = true := by
    unfold m24_inS; rw [hyd]; constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact h
      · exact absurd h djy
    · intro h; exact Or.inl ⟨h, hy⟩
  unfold twoSidedColors colorsOn
  rw [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_biUnion]
  cases hfa : f a <;> cases hfb : f b <;> simp only [hfa, hfb, ne_eq, not_true_eq_false] at hf
  · exact ⟨⟨⟨y, hyl⟩, by simp [m24_mem_S, hSy, hfb], hcy⟩, ⟨⟨x, hxl⟩, by simp [m24_mem_S, m24_mem_R, hSx, hfa], hcx⟩⟩
  · exact ⟨⟨⟨x, hxl⟩, by simp [m24_mem_S, m24_mem_R, hSx, hfa], hcx⟩, ⟨⟨y, hyl⟩, by simp [m24_mem_S, m24_mem_R, hSy, hfb], hcy⟩⟩

theorem m24_final (q : ℕ) (henough : 2 * q ≤ t + j * ((t + 1) / 2)) :
    K ≤ colorCount h' ∨ ∃ s r : Finset (Fin h'.length),
      CoveringBipartition (historyGraph h') s r ∧ q ≤ (twoSidedColors h' s r).card := by
  classical
  by_cases hK : K ≤ colorCount h'
  · exact Or.inl hK
  right
  push Not at hK
  obtain ⟨Big, hBig, hpair⟩ := m24_count K q (allColors h') hK
    (fun i => colsOf h' (L.getD i (∅, ∅)).1)
    (fun i hi => ⟨fun c hc => by
      unfold colsOf at hc
      obtain ⟨x, _, hcx⟩ := Finset.mem_biUnion.1 hc
      exact colorsAt_subset_allColors h' x hcx, henough.trans (hok i hi).cols⟩)
  have hKpos : 0 < K := by omega
  have : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
  choose! a b hab hca hcb using hpair
  obtain ⟨g, hg⟩ := m24_orient K q Big hBig a b (fun c hc => hab c hc)
  let f : ℕ → Bool := fun i => if hi : i < K then g ⟨i, hi⟩ else false
  refine ⟨_, _, m24_bip t j K L h' hlen hok f, hg.trans (Finset.card_le_card ?_)⟩
  intro c hc
  rw [Finset.mem_filter] at hc
  have hfa : f (a c) = g (a c) := by simp [f]
  have hfb : f (b c) = g (b c) := by simp [f]
  convert m24_twoSided t j K L h' hlen hok f c (a c) (b c) (a c).isLt (b c).isLt
    (by rw [hfa, hfb]; exact hc.2) (hca c hc.1) (hcb c hc.1)

end final

theorem m24_colorable2 {n : ℕ} (G : SimpleGraph (Fin n)) (s r : Finset (Fin n))
    (hb : CoveringBipartition G s r) : G.Colorable 2 := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ s then 0 else 1) ?_⟩
  intro v w hvw
  rcases hb.1.mem_of_adj hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · have hv' : v ∈ s := by exact_mod_cast hv
    have hw' : w ∉ s := fun h => Set.disjoint_left.1 hb.1.disjoint (by exact_mod_cast h) hw
    simp [hv', hw']
  · have hw' : w ∈ s := by exact_mod_cast hw
    have hv' : v ∉ s := fun h => Set.disjoint_left.1 hb.1.disjoint (by exact_mod_cast h) hv
    simp [hv', hw']

theorem m24_nat (t q : ℕ) (ht : 1 ≤ t) (htq : t ≤ q) :
    2 * q ≤ t + (2 * q - t + (t + 1) / 2 - 1) / ((t + 1) / 2) * ((t + 1) / 2) ∧
    ((2 * q - t + (t + 1) / 2 - 1) / ((t + 1) / 2) + 1) * t ≤ 4 * q := by
  set s := (t + 1) / 2 with hs
  have hs1 : 1 ≤ s := by omega
  have hs2 : t ≤ 2 * s := by omega
  have hs3 : 2 * s ≤ t + 1 := by omega
  set j := (2 * q - t + s - 1) / s with hj
  have h1 : 2 * q - t + s - 1 < j * s + s := by
    have := Nat.lt_div_mul_add (a := 2 * q - t + s - 1) (show 0 < s by omega)
    rw [hj]; linarith
  have h2 : j * s ≤ 2 * q - t + s - 1 := Nat.div_mul_le_self _ _
  refine ⟨by omega, ?_⟩
  have h3 : j * t ≤ j * (2 * s) := Nat.mul_le_mul_left _ hs2
  have h4 : j * (2 * s) = 2 * (j * s) := by ring
  have h5 : (j + 1) * t = j * t + t := by ring
  omega

theorem m24_pow_le (t q j : ℕ) (ht : 1 ≤ t) (hjt : (j + 1) * t ≤ 4 * q) :
    ((ampSize j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * (q : ℝ) / (t : ℝ)) := by
  have h1 : ((ampSize j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    unfold ampSize
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub this]; push_cast; linarith
  refine h1.trans ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  rw [le_div_iff₀ htr]
  exact_mod_cast hjt

theorem m24_two_sided :
    ∃ C : ℝ, 0 < C ∧ ∀ K t q : ℕ, 2 ≤ K → 1 ≤ t → t ≤ q → q ≤ K →
      ∀ A : OnlineRule, ProperOn t 2 A →
        ∃ S : Construction,
          BipartiteConstruction t (C * (K : ℝ) * (2 : ℝ) ^ (C * (q : ℝ) / (t : ℝ))) S ∧
          (K ≤ colorCount (play A S []) ∨
            ∃ s r : Finset (Fin (play A S []).length),
              CoveringBipartition (historyGraph (play A S [])) s r ∧
              q ≤ (twoSidedColors (play A S []) s r).card) := by
  refine ⟨4, by norm_num, ?_⟩
  intro K t q hK ht htq hqK A hA
  obtain ⟨hen, hjt⟩ := m24_nat t q ht htq
  set j := (2 * q - t + (t + 1) / 2 - 1) / ((t + 1) / 2) with hj
  let S : Construction := (copies j ∅ K).toC [] (fun _ _ => Construction.stop)
  have hAO : AllOutcomes t S [] (fun h' => ∃ L : List (Finset ℕ × Finset ℕ),
      h'.length = K * ampSize j ∧
      ∀ i < K, CopyOK t j h' (0 + i * ampSize j) (L.getD i (∅, ∅))) := by
    show AllOutcomes t ((copies j ∅ K).toC [] (fun _ _ => Construction.stop)) [] _
    rw [Prog.AO_toC]
    refine Prog.AO_mono (m24_copies t j K []) ?_
    rintro L h' - ⟨_, hl, hok⟩
    exact ⟨L, by simpa using hl, fun i hi => hok i hi⟩
  refine ⟨S, ?_, ?_⟩
  · refine AllOutcomes_mono hAO ?_
    rintro h' - ⟨L, hl, hok⟩
    refine ⟨?_, _, _, m24_bip t j K L h' hl hok (fun _ => true)⟩
    rw [hl]; push_cast
    have hB := m24_pow_le t q j ht hjt
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hE : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * (q : ℝ) / (t : ℝ)) := by positivity
    calc (K : ℝ) * (ampSize j : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ (4 * (q : ℝ) / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hB hK0
      _ ≤ 4 * (K : ℝ) * (2 : ℝ) ^ (4 * (q : ℝ) / (t : ℝ)) := by nlinarith
  · have hAO2 : AllOutcomes t S [] (fun h => (historyGraph h).Colorable 2 ∧
        h.length ≤ K * ampSize j ∧ ∃ L : List (Finset ℕ × Finset ℕ),
        h.length = K * ampSize j ∧
        ∀ i < K, CopyOK t j h (0 + i * ampSize j) (L.getD i (∅, ∅))) := by
      refine AllOutcomes_mono hAO ?_
      rintro h' - ⟨L, hl, hok⟩
      exact ⟨m24_colorable2 _ _ _ (m24_bip t j K L h' hl hok (fun _ => true)), hl.le, L, hl, hok⟩
    obtain ⟨⟨L, hl, hok⟩, -, -, -⟩ := play_of_AO hAO2 (hA (K * ampSize j))
    exact m24_final t j K L _ hl hok q hen

end OTCX
end OnlineThreeColorBounds.LowerBound

open OnlineThreeColorBounds.LowerBound in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ K t q : ℕ, 2 ≤ K → 1 ≤ t → t ≤ q → q ≤ K →
      ∀ A : OnlineRule, ProperOn t 2 A →
        ∃ S : Construction,
          BipartiteConstruction t (C * (K : ℝ) * (2 : ℝ) ^ (C * (q : ℝ) / (t : ℝ))) S ∧
          (K ≤ colorCount (play A S []) ∨
            ∃ s r : Finset (Fin (play A S []).length),
              CoveringBipartition (historyGraph (play A S [])) s r ∧
              q ≤ (twoSidedColors (play A S []) s r).card) :=
  OnlineThreeColorBounds.LowerBound.OTCX.m24_two_sided
