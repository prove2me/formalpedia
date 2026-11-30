-- Prove2me | Definitions.hex_9c.hex_c0.Def_ShiAuthentication_BA_PolyM
-- name    : ShiAuthentication_BA_PolyM
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T00:15:40.618728+00:00
-- url     : https://prove2.me/theorems/9cc0d2c7-32bf-578c-adc7-95697ea81f51
-- title:
--   The fractional matching functional lies between $\nu$ and $\tau$
-- statement:
--   Proves that the computable functional $\mathrm{fracMM}$ (half the augmenting-path matching number of the bipartite double cover of the loop-free core, plus the number of loop vertices) satisfies
--
--   $$
--   \nu(E)\le \mathrm{fracMM}(E)\le\tau(E)
--   $$
--
--   for every finite edge set $E$ (`MatchBound fracMM`).
--
--   The augmenting-path algorithm is maximum. Augmenting along a stored alternating path enlarges the matching by one, and at the breadth-first fixpoint the Kőnig set (unreached left vertices together with reached right vertices) is a vertex cover no larger than the matching. The cover and matching bounds then follow by comparing $E$ with its double cover.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, Theorem 4.6 (p. 21), proof p. 22 ("Checking signatures, constructing Γp, and finding a maximum matching require polynomial computation")

import Definitions.hex_2c.hex_42.Def_ShiAuthentication_BA_FracMatch

set_option autoImplicit false



namespace ShiAuthentication.BA.Poly

open ShiAuthentication.BA ShiAuthentication.BA.FracMatch

def mb_IsBM (V : List ℕ) (adj : ℕ → ℕ → Bool) (M : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ M, e.1 ∈ V ∧ e.2 ∈ V ∧ adj e.1 e.2 = true) ∧
  (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup

theorem mb_mateR_some {M : List (ℕ × ℕ)} {r l : ℕ} (h : mateR M r = some l) : (l, r) ∈ M := by
  unfold mateR at h
  cases hf : M.find? (fun p => p.2 == r) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    subst h; subst hp; exact hm

theorem mb_mateR_none {M : List (ℕ × ℕ)} {r : ℕ} : mateR M r = none ↔ ∀ p ∈ M, p.2 ≠ r := by
  unfold mateR
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp

theorem mb_mateR_isSome {M : List (ℕ × ℕ)} {r : ℕ} (h : ∃ p ∈ M, p.2 = r) :
    ∃ l, mateR M r = some l := by
  cases hm : mateR M r with
  | none => obtain ⟨p, hp, hpr⟩ := h; exact absurd hpr (mb_mateR_none.1 hm p hp)
  | some l => exact ⟨l, rfl⟩

theorem mb_inj_fst {M : List (ℕ × ℕ)} (h : (M.map Prod.fst).Nodup) {p q : ℕ × ℕ}
    (hp : p ∈ M) (hq : q ∈ M) (e : p.1 = q.1) : p = q :=
  List.inj_on_of_nodup_map h hp hq e

theorem mb_inj_snd {M : List (ℕ × ℕ)} (h : (M.map Prod.snd).Nodup) {p q : ℕ × ℕ}
    (hp : p ∈ M) (hq : q ∈ M) (e : p.2 = q.2) : p = q :=
  List.inj_on_of_nodup_map h hp hq e

theorem mb_len_le {α : Type} (l : List α) (f : α → ℕ) (hn : (l.map f).Nodup) (S : Finset ℕ)
    (hS : ∀ a ∈ l, f a ∈ S) : l.length ≤ S.card := by
  have h1 : (l.map f).toFinset.card = l.length := by
    rw [List.toFinset_card_of_nodup hn, List.length_map]
  rw [← h1]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset, List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact hS a ha

theorem mb_len_le_V {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)} (h : mb_IsBM V adj M) :
    M.length ≤ V.length :=
  (mb_len_le M Prod.fst h.2.1 V.toFinset (fun e he => List.mem_toFinset.2 (h.1 e he).1)).trans
    (List.toFinset_card_le V)

def mb_PathOK (V : List ℕ) (adj : ℕ → ℕ → Bool) (M : List (ℕ × ℕ)) (Q : List (ℕ × ℕ))
    (l r : ℕ) : Prop :=
  ((Q ++ [(l, r)]).map Prod.snd).Nodup ∧ ((Q ++ [(l, r)]).map Prod.fst).Nodup ∧
  (∀ e ∈ Q ++ [(l, r)], e.1 ∈ V ∧ e.2 ∈ V ∧ adj e.1 e.2 = true) ∧
  (∀ e ∈ Q ++ [(l, r)], (∀ p ∈ M, p.1 ≠ e.1) ∨ ∃ e' ∈ Q, (e.1, e'.2) ∈ M) ∧
  (∀ e ∈ Q, ∃ p ∈ M, p.2 = e.2)

theorem mb_augment {V : List ℕ} {adj : ℕ → ℕ → Bool} {M Q : List (ℕ × ℕ)} {l r : ℕ}
    (hM : mb_IsBM V adj M) (hP : mb_PathOK V adj M Q l r) (hr : ∀ p ∈ M, p.2 ≠ r) :
    mb_IsBM V adj (augment M (Q ++ [(l, r)])) ∧
      (augment M (Q ++ [(l, r)])).length = M.length + 1 := by
  obtain ⟨hMe, hMl, hMr⟩ := hM
  obtain ⟨hPr, hPl, hPe, hPf, hQm⟩ := hP
  set P := Q ++ [(l, r)] with hPdef
  have hkeep : ∀ e : ℕ × ℕ, (!(P.any (fun p => p.2 == e.2))) = true ↔ e.2 ∉ P.map Prod.snd := by
    intro e; simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq,
      List.mem_map, not_exists, not_and]
  unfold augment
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with h | h
    · exact hMe e (List.mem_of_mem_filter h)
    · exact hPe e h
  · rw [List.map_append, List.nodup_append]
    refine ⟨(hMl.sublist ((List.filter_sublist).map _)), hPl, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_map, List.mem_filter] at hx hy
    obtain ⟨e, ⟨heM, hek⟩, rfl⟩ := hx
    obtain ⟨e2, he2P, he2⟩ := hy
    rcases hPf e2 he2P with hfree | ⟨e', he'Q, he'M⟩
    · exact hfree e heM he2.symm
    · have := mb_inj_fst hMl heM he'M (by simp [he2])
      have hk := (hkeep e).1 hek
      apply hk
      rw [this]
      exact List.mem_map.2 ⟨e', List.mem_append_left _ he'Q, rfl⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨(hMr.sublist ((List.filter_sublist).map _)), hPr, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_map, List.mem_filter] at hx
    obtain ⟨e, ⟨heM, hek⟩, rfl⟩ := hx
    exact (hkeep e).1 hek hy
  · rw [List.length_append]
    have hsplit := List.length_eq_length_filter_add (l := M)
      (fun e => !(P.any (fun p => p.2 == e.2)))
    have hP_len : P.length = Q.length + 1 := by simp [hPdef]
    have hQr : (Q.map Prod.snd).Nodup := by
      have := hPr; rw [hPdef, List.map_append] at this; exact (List.nodup_append.1 this).1
    set N := M.filter (fun e => !!(P.any (fun p => p.2 == e.2))) with hN
    have hNr : (N.map Prod.snd).Nodup := hMr.sublist ((List.filter_sublist).map _)
    have hNmem : ∀ e ∈ N, e ∈ M ∧ e.2 ∈ P.map Prod.snd := by
      intro e he
      rw [hN, List.mem_filter] at he
      refine ⟨he.1, ?_⟩
      have := he.2; simp only [Bool.not_not, List.any_eq_true, beq_iff_eq] at this
      obtain ⟨p, hp, hpe⟩ := this
      exact List.mem_map.2 ⟨p, hp, hpe⟩
    have h1 : N.length ≤ Q.length := by
      have := mb_len_le N Prod.snd hNr (Q.map Prod.snd).toFinset (by
        intro e he
        obtain ⟨heM, heP⟩ := hNmem e he
        rw [hPdef, List.map_append, List.mem_append] at heP
        rcases heP with h | h
        · exact List.mem_toFinset.2 h
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
          exact absurd h (hr e heM))
      rwa [List.toFinset_card_of_nodup hQr, List.length_map] at this
    have h2 : Q.length ≤ N.length := by
      have := mb_len_le Q Prod.snd hQr (N.map Prod.snd).toFinset (by
        intro e he
        obtain ⟨p, hpM, hpe⟩ := hQm e he
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨p, ?_, hpe⟩
        rw [hN, List.mem_filter]
        refine ⟨hpM, ?_⟩
        simp only [Bool.not_not, List.any_eq_true, beq_iff_eq]
        exact ⟨e, List.mem_append_left _ he, hpe.symm⟩)
      rwa [List.toFinset_card_of_nodup hNr, List.length_map] at this
    omega

def mb_Inv (V : List ℕ) (adj : ℕ → ℕ → Bool) (M : List (ℕ × ℕ))
    (acc : List (ℕ × List (ℕ × ℕ))) : Prop :=
  (acc.map Prod.fst).Nodup ∧ ∀ q ∈ acc, (∃ Q l, q.2 = Q ++ [(l, q.1)] ∧ mb_PathOK V adj M Q l q.1) ∧
    ∀ e ∈ q.2, e.2 ∈ acc.map Prod.fst

def mb_ActOK (V : List ℕ) (adj : ℕ → ℕ → Bool) (M : List (ℕ × ℕ))
    (reach : List (ℕ × List (ℕ × ℕ))) (a : ℕ × List (ℕ × ℕ)) : Prop :=
  a.1 ∈ V ∧ ((a.2 = [] ∧ ∀ p ∈ M, p.1 ≠ a.1) ∨
    ∃ Q l rq, a.2 = Q ++ [(l, rq)] ∧ mb_PathOK V adj M Q l rq ∧ (a.1, rq) ∈ M) ∧
    ∀ e ∈ a.2, e.2 ∈ reach.map Prod.fst

theorem mb_actives_ok {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)}
    {reach : List (ℕ × List (ℕ × ℕ))} (hM : mb_IsBM V adj M) (hI : mb_Inv V adj M reach) :
    ∀ a ∈ actives V M reach, mb_ActOK V adj M reach a := by
  intro a ha
  unfold actives at ha
  rcases List.mem_append.1 ha with h | h
  · simp only [List.mem_map, List.mem_filter] at h
    obtain ⟨l, ⟨hlV, hfree⟩, rfl⟩ := h
    refine ⟨hlV, Or.inl ⟨rfl, ?_⟩, by simp⟩
    intro p hp hpl
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq] at hfree
    exact hfree p hp hpl
  · simp only [List.mem_filterMap, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, l, hl, rfl⟩ := h
    have hlM := mb_mateR_some hl
    obtain ⟨⟨Q, l', hq2, hP⟩, hsub⟩ := hI.2 q hq
    exact ⟨(hM.1 _ hlM).1, Or.inr ⟨Q, l', q.1, hq2, hP, hlM⟩, hsub⟩

theorem mb_extend {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)}
    {reach : List (ℕ × List (ℕ × ℕ))} {a : ℕ × List (ℕ × ℕ)} {r : ℕ}
    (hM : mb_IsBM V adj M) (ha : mb_ActOK V adj M reach a) (hrV : r ∈ V)
    (hadj : adj a.1 r = true) (hr : r ∉ reach.map Prod.fst) :
    mb_PathOK V adj M a.2 a.1 r := by
  obtain ⟨haV, hcase, hsub⟩ := ha
  rcases hcase with ⟨h2, hfree⟩ | ⟨Q, l, rq, h2, hP, hM1⟩
  · rw [h2]
    refine ⟨by simp, by simp, ?_, ?_, by simp⟩
    · intro e he; simp at he; subst he; exact ⟨haV, hrV, hadj⟩
    · intro e he; simp at he; subst he; exact Or.inl hfree
  · obtain ⟨hPr, hPl, hPe, hPf, hQm⟩ := hP
    have hrq : rq ∉ Q.map Prod.snd := by
      rw [List.map_append, List.nodup_append] at hPr
      intro h; exact hPr.2.2 _ h _ (by simp) rfl
    rw [h2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_append (l₁ := Q ++ [(l, rq)]), List.nodup_append]
      refine ⟨hPr, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst hxy
      apply hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact hsub e (by rw [h2]; exact he)
    · rw [List.map_append (l₁ := Q ++ [(l, rq)]), List.nodup_append]
      refine ⟨hPl, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst hxy
      obtain ⟨e, he, hea⟩ := List.mem_map.1 hx
      rcases hPf e he with hfree | ⟨e', he'Q, he'M⟩
      · exact hfree _ hM1 hea.symm
      · have := mb_inj_fst hM.2.1 he'M hM1 (by simp [hea])
        simp only [Prod.mk.injEq] at this
        exact hrq (List.mem_map.2 ⟨e', he'Q, this.2⟩)
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact hPe e h
      · simp at h; subst h; exact ⟨haV, hrV, hadj⟩
    · intro e he
      rcases List.mem_append.1 he with h | h
      · rcases hPf e h with h' | ⟨e', he', h''⟩
        · exact Or.inl h'
        · exact Or.inr ⟨e', List.mem_append_left _ he', h''⟩
      · simp at h; subst h
        exact Or.inr ⟨(l, rq), by simp, hM1⟩
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact hQm e h
      · simp at h; subst h; exact ⟨_, hM1, rfl⟩

def mb_inner (adj : ℕ → ℕ → Bool) (a : ℕ × List (ℕ × ℕ)) (acc' : List (ℕ × List (ℕ × ℕ)))
    (r : ℕ) : List (ℕ × List (ℕ × ℕ)) :=
  if adj a.1 r && !(acc'.any (fun q => q.1 == r)) then acc' ++ [(r, a.2 ++ [(a.1, r)])] else acc'

theorem mb_bfsStep_eq (V : List ℕ) (adj : ℕ → ℕ → Bool) (M : List (ℕ × ℕ))
    (reach : List (ℕ × List (ℕ × ℕ))) :
    bfsStep V adj M reach =
      (actives V M reach).foldl (fun acc a => V.foldl (mb_inner adj a) acc) reach := rfl

theorem mb_any_fst (acc : List (ℕ × List (ℕ × ℕ))) (r : ℕ) :
    acc.any (fun q => q.1 == r) = true ↔ r ∈ acc.map Prod.fst := by
  simp only [List.any_eq_true, beq_iff_eq, List.mem_map]

theorem mb_inner_ext (adj : ℕ → ℕ → Bool) (a : ℕ × List (ℕ × ℕ)) (W : List ℕ) :
    ∀ acc, ∃ X, W.foldl (mb_inner adj a) acc = acc ++ X := by
  induction W with
  | nil => intro acc; exact ⟨[], by simp⟩
  | cons r W ih =>
    intro acc
    rw [List.foldl_cons]
    obtain ⟨X, hX⟩ := ih (mb_inner adj a acc r)
    rw [hX]
    unfold mb_inner
    split_ifs
    · exact ⟨[(r, a.2 ++ [(a.1, r)])] ++ X, by rw [List.append_assoc]⟩
    · exact ⟨X, rfl⟩

theorem mb_inner_cover (adj : ℕ → ℕ → Bool) (a : ℕ × List (ℕ × ℕ)) (W : List ℕ) :
    ∀ acc, (∀ r ∈ W, adj a.1 r = true → r ∈ (W.foldl (mb_inner adj a) acc).map Prod.fst) ∧
      (∀ x ∈ acc.map Prod.fst, x ∈ (W.foldl (mb_inner adj a) acc).map Prod.fst) := by
  induction W with
  | nil => intro acc; exact ⟨by simp, fun x hx => by simpa using hx⟩
  | cons r W ih =>
    intro acc
    rw [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (mb_inner adj a acc r)
    refine ⟨?_, fun x hx => ih2 x ?_⟩
    · intro r' hr' hadj
      rcases List.mem_cons.1 hr' with rfl | h
      · apply ih2
        unfold mb_inner
        by_cases hin : r' ∈ acc.map Prod.fst
        · have : (acc.any (fun q => q.1 == r')) = true := (mb_any_fst _ _).2 hin
          simp only [this, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
          exact hin
        · have : (acc.any (fun q => q.1 == r')) = false := by
            cases h : acc.any (fun q => q.1 == r')
            · rfl
            · exact absurd ((mb_any_fst _ _).1 h) hin
          simp only [this, hadj, Bool.not_false, Bool.and_self, if_true, List.map_append,
            List.mem_append]
          right; simp
      · exact ih1 r' h hadj
    · unfold mb_inner
      split_ifs
      · rw [List.map_append]; exact List.mem_append_left _ hx
      · exact hx

theorem mb_outer_ext (V : List ℕ) (adj : ℕ → ℕ → Bool) (A : List (ℕ × List (ℕ × ℕ))) :
    ∀ acc, ∃ X, A.foldl (fun acc a => V.foldl (mb_inner adj a) acc) acc = acc ++ X := by
  induction A with
  | nil => intro acc; exact ⟨[], by simp⟩
  | cons a A ih =>
    intro acc
    rw [List.foldl_cons]
    obtain ⟨X, hX⟩ := ih (V.foldl (mb_inner adj a) acc)
    obtain ⟨Y, hY⟩ := mb_inner_ext adj a V acc
    exact ⟨Y ++ X, by rw [hX, hY, List.append_assoc]⟩

theorem mb_outer_cover (V : List ℕ) (adj : ℕ → ℕ → Bool) (A : List (ℕ × List (ℕ × ℕ))) :
    ∀ acc, ∀ a ∈ A, ∀ r ∈ V, adj a.1 r = true →
      r ∈ (A.foldl (fun acc a => V.foldl (mb_inner adj a) acc) acc).map Prod.fst := by
  induction A with
  | nil => intro acc a ha; simp at ha
  | cons a A ih =>
    intro acc a' ha' r hr hadj
    rw [List.foldl_cons]
    rcases List.mem_cons.1 ha' with rfl | h
    · have h1 := (mb_inner_cover adj a' V acc).1 r hr hadj
      obtain ⟨X, hX⟩ := mb_outer_ext V adj A (V.foldl (mb_inner adj a') acc)
      rw [hX, List.map_append]; exact List.mem_append_left _ h1
    · exact ih _ a' h r hr hadj

def mb_FInv (V : List ℕ) (adj : ℕ → ℕ → Bool) (M : List (ℕ × ℕ))
    (reach acc : List (ℕ × List (ℕ × ℕ))) : Prop :=
  mb_Inv V adj M acc ∧ ∀ x ∈ reach.map Prod.fst, x ∈ acc.map Prod.fst

theorem mb_inner_step_inv {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)}
    {reach acc : List (ℕ × List (ℕ × ℕ))} {a : ℕ × List (ℕ × ℕ)} {r : ℕ}
    (hM : mb_IsBM V adj M) (ha : mb_ActOK V adj M reach a) (hrV : r ∈ V)
    (hF : mb_FInv V adj M reach acc) : mb_FInv V adj M reach (mb_inner adj a acc r) := by
  unfold mb_inner
  split_ifs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    obtain ⟨hadj, hnot⟩ := hc
    have hrn : r ∉ acc.map Prod.fst := by
      intro h; rw [← mb_any_fst] at h; rw [h] at hnot; exact Bool.noConfusion hnot
    obtain ⟨⟨hnd, hq⟩, hre⟩ := hF
    have hsub : ∀ x ∈ acc.map Prod.fst, x ∈ (acc ++ [(r, a.2 ++ [(a.1, r)])]).map Prod.fst := by
      intro x hx; rw [List.map_append]; exact List.mem_append_left _ hx
    refine ⟨⟨?_, ?_⟩, fun x hx => hsub x (hre x hx)⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst hxy; exact hrn hx
    · intro q hqm
      rcases List.mem_append.1 hqm with h | h
      · obtain ⟨h1, h2⟩ := hq q h
        exact ⟨h1, fun e he => hsub _ (h2 e he)⟩
      · simp only [List.mem_singleton] at h
        subst h
        refine ⟨⟨a.2, a.1, rfl, mb_extend hM ha hrV hadj (fun h => hrn (hre _ h))⟩, ?_⟩
        intro e he
        rcases List.mem_append.1 he with h | h
        · exact hsub _ (hre _ (ha.2.2 e h))
        · simp only [List.mem_singleton] at h; subst h
          rw [List.map_append]; simp
  · exact hF

theorem mb_inner_inv {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)}
    {reach : List (ℕ × List (ℕ × ℕ))} {a : ℕ × List (ℕ × ℕ)}
    (hM : mb_IsBM V adj M) (ha : mb_ActOK V adj M reach a) (W : List ℕ) (hW : ∀ r ∈ W, r ∈ V) :
    ∀ acc, mb_FInv V adj M reach acc → mb_FInv V adj M reach (W.foldl (mb_inner adj a) acc) := by
  induction W with
  | nil => intro acc h; exact h
  | cons r W ih =>
    intro acc h
    rw [List.foldl_cons]
    exact ih (fun x hx => hW x (List.mem_cons_of_mem _ hx)) _
      (mb_inner_step_inv hM ha (hW r List.mem_cons_self) h)

theorem mb_outer_inv {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)}
    {reach : List (ℕ × List (ℕ × ℕ))} (hM : mb_IsBM V adj M) (A : List (ℕ × List (ℕ × ℕ)))
    (hA : ∀ a ∈ A, mb_ActOK V adj M reach a) :
    ∀ acc, mb_FInv V adj M reach acc →
      mb_FInv V adj M reach (A.foldl (fun acc a => V.foldl (mb_inner adj a) acc) acc) := by
  induction A with
  | nil => intro acc h; exact h
  | cons a A ih =>
    intro acc h
    rw [List.foldl_cons]
    exact ih (fun x hx => hA x (List.mem_cons_of_mem _ hx)) _
      (mb_inner_inv hM (hA a List.mem_cons_self) V (fun r hr => hr) acc h)

theorem mb_bfsStep_inv {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)}
    {reach : List (ℕ × List (ℕ × ℕ))} (hM : mb_IsBM V adj M) (hI : mb_Inv V adj M reach) :
    mb_Inv V adj M (bfsStep V adj M reach) := by
  rw [mb_bfsStep_eq]
  exact (mb_outer_inv hM _ (mb_actives_ok hM hI) reach ⟨hI, fun x hx => hx⟩).1

theorem mb_Inv_nil (V : List ℕ) (adj : ℕ → ℕ → Bool) (M : List (ℕ × ℕ)) : mb_Inv V adj M [] :=
  ⟨by simp, by simp⟩

theorem mb_Inv_len {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)}
    {acc : List (ℕ × List (ℕ × ℕ))} (hI : mb_Inv V adj M acc) : acc.length ≤ V.length := by
  refine (mb_len_le acc Prod.fst hI.1 V.toFinset ?_).trans (List.toFinset_card_le V)
  intro q hq
  obtain ⟨⟨Q, l, _, hP⟩, _⟩ := hI.2 q hq
  exact List.mem_toFinset.2 (hP.2.2.1 (l, q.1) (by simp)).2.1

theorem mb_iter_fix {X : Type} (f : List X → List X) (P : List X → Prop) (N : ℕ)
    (init : List X) (h0 : P init)
    (hf : ∀ x, P x → P (f x) ∧ (∃ Y, f x = x ++ Y) ∧ x.length ≤ N) :
    P (f^[N + 1] init) ∧ f (f^[N + 1] init) = f^[N + 1] init := by
  have claim : ∀ k, P (f^[k] init) ∧
      (f (f^[k] init) = f^[k] init ∨ k ≤ (f^[k] init).length) := by
    intro k
    induction k with
    | zero => exact ⟨h0, Or.inr (Nat.zero_le _)⟩
    | succ k ih =>
      obtain ⟨hP, hor⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hP', ⟨Y, hY⟩, _⟩ := hf _ hP
      refine ⟨hP', ?_⟩
      by_cases hfix : f (f^[k] init) = f^[k] init
      · left; rw [hfix, hfix]
      · right
        have hYne : Y ≠ [] := by rintro rfl; simp at hY; exact hfix hY
        have : (f (f^[k] init)).length = (f^[k] init).length + Y.length := by
          rw [hY, List.length_append]
        have hYl : 0 < Y.length := List.length_pos_iff.2 hYne
        rcases hor with h | h
        · exact absurd h hfix
        · omega
  obtain ⟨hP, hor⟩ := claim (N + 1)
  refine ⟨hP, ?_⟩
  rcases hor with h | h
  · exact h
  · have := (hf _ hP).2.2; omega

theorem mb_bfs_spec {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)} (hM : mb_IsBM V adj M) :
    mb_Inv V adj M (bfs V adj M) ∧ bfsStep V adj M (bfs V adj M) = bfs V adj M := by
  unfold bfs
  refine mb_iter_fix (bfsStep V adj M) (mb_Inv V adj M) V.length [] (mb_Inv_nil V adj M) ?_
  intro x hx
  refine ⟨mb_bfsStep_inv hM hx, ?_, mb_Inv_len hx⟩
  rw [mb_bfsStep_eq]; exact mb_outer_ext V adj _ x

theorem mb_konig {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)}
    {R : List (ℕ × List (ℕ × ℕ))} (hM : mb_IsBM V adj M)
    (hfix : bfsStep V adj M R = R) (hmat : ∀ q ∈ R, ∃ p ∈ M, p.2 = q.1)
    (M' : List (ℕ × ℕ)) (hM' : mb_IsBM V adj M') : M'.length ≤ M.length := by
  have hclos : ∀ a ∈ actives V M R, ∀ r ∈ V, adj a.1 r = true → r ∈ R.map Prod.fst := by
    intro a ha r hr hadj
    have := mb_outer_cover V adj (actives V M R) R a ha r hr hadj
    rwa [← mb_bfsStep_eq, hfix] at this
  set ZL := (actives V M R).map Prod.fst with hZL
  have hfreeZ : ∀ l ∈ V, (∀ p ∈ M, p.1 ≠ l) → l ∈ ZL := by
    intro l hl hfree
    rw [hZL, List.mem_map]
    refine ⟨(l, []), ?_, rfl⟩
    unfold actives
    apply List.mem_append_left
    rw [List.mem_map]
    refine ⟨l, List.mem_filter.2 ⟨hl, ?_⟩, rfl⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq]
    exact hfree
  have hmateZ : ∀ q ∈ R, ∀ l, mateR M q.1 = some l → l ∈ ZL := by
    intro q hq l hl
    rw [hZL, List.mem_map]
    refine ⟨(l, q.2), ?_, rfl⟩
    unfold actives
    apply List.mem_append_right
    rw [List.mem_filterMap]
    exact ⟨q, hq, by rw [hl]; rfl⟩
  have hs1 := List.length_eq_length_filter_add (l := M') (fun e => decide (e.1 ∈ ZL))
  have hs2 := List.length_eq_length_filter_add (l := M) (fun e => decide (e.1 ∈ ZL))
  set A1 := M'.filter (fun e => decide (e.1 ∈ ZL))
  set A2 := M'.filter (fun e => !decide (e.1 ∈ ZL))
  set B1 := M.filter (fun e => decide (e.1 ∈ ZL))
  set B2 := M.filter (fun e => !decide (e.1 ∈ ZL))
  have h1 : A1.length ≤ B1.length := by
    have hn : (A1.map Prod.snd).Nodup := hM'.2.2.sublist ((List.filter_sublist).map _)
    have hB : (B1.map Prod.snd).Nodup := hM.2.2.sublist ((List.filter_sublist).map _)
    refine (mb_len_le A1 Prod.snd hn (B1.map Prod.snd).toFinset ?_).trans ?_
    · intro e he
      rw [List.mem_filter] at he
      obtain ⟨heM', hez⟩ := he
      have hez' : e.1 ∈ ZL := of_decide_eq_true hez
      obtain ⟨a, ha, hae⟩ := List.mem_map.1 hez'
      obtain ⟨_, hrV, hadj⟩ := hM'.1 e heM'
      have hr := hclos a ha e.2 hrV (by rw [hae]; exact hadj)
      obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hr
      obtain ⟨l, hl⟩ := mb_mateR_isSome (hmat q hq)
      have hlM := mb_mateR_some hl
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨(l, q.1), List.mem_filter.2 ⟨hlM, decide_eq_true (hmateZ q hq l hl)⟩, ?_⟩
      exact hqe
    · rw [List.toFinset_card_of_nodup hB, List.length_map]
  have h2 : A2.length ≤ B2.length := by
    have hn : (A2.map Prod.fst).Nodup := hM'.2.1.sublist ((List.filter_sublist).map _)
    have hB : (B2.map Prod.fst).Nodup := hM.2.1.sublist ((List.filter_sublist).map _)
    refine (mb_len_le A2 Prod.fst hn (B2.map Prod.fst).toFinset ?_).trans ?_
    · intro e he
      rw [List.mem_filter] at he
      obtain ⟨heM', hez⟩ := he
      have hez' : e.1 ∉ ZL := by simpa using hez
      obtain ⟨hlV, _, _⟩ := hM'.1 e heM'
      have : ∃ p ∈ M, p.1 = e.1 := by
        by_contra hc
        push Not at hc
        exact hez' (hfreeZ e.1 hlV hc)
      obtain ⟨p, hpM, hpe⟩ := this
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨p, List.mem_filter.2 ⟨hpM, ?_⟩, hpe⟩
      rw [hpe]; simpa using hez'
    · rw [List.toFinset_card_of_nodup hB, List.length_map]
  omega

theorem mb_augStep {V : List ℕ} {adj : ℕ → ℕ → Bool} {M : List (ℕ × ℕ)} (hM : mb_IsBM V adj M) :
    mb_IsBM V adj (augStep V adj M) ∧ ((augStep V adj M).length = M.length + 1 ∨
      (∀ M', mb_IsBM V adj M' → M'.length ≤ M.length) ∧ augStep V adj M = M) := by
  obtain ⟨hI, hfix⟩ := mb_bfs_spec (adj := adj) hM
  cases hq : (bfs V adj M).find? (fun q => (mateR M q.1).isNone) with
  | some q =>
    have heq : augStep V adj M = augment M q.2 := by simp only [augStep, hq]
    rw [heq]
    have hqm := List.mem_of_find?_eq_some hq
    have hqn := List.find?_some hq
    have hfree : ∀ p ∈ M, p.2 ≠ q.1 := mb_mateR_none.1 (Option.isNone_iff_eq_none.1 hqn)
    obtain ⟨⟨Q, l, hq2, hP⟩, _⟩ := hI.2 q hqm
    rw [hq2]
    obtain ⟨h1, h2⟩ := mb_augment hM hP hfree
    exact ⟨h1, Or.inl h2⟩
  | none =>
    have heq : augStep V adj M = M := by simp only [augStep, hq]
    rw [heq]
    refine ⟨hM, Or.inr ⟨fun M' hM' => mb_konig hM hfix ?_ M' hM', rfl⟩⟩
    intro q hqm
    have := List.find?_eq_none.1 hq q hqm
    cases hm : mateR M q.1 with
    | none => rw [hm] at this; exact absurd rfl this
    | some l => exact ⟨(l, q.1), mb_mateR_some hm, rfl⟩

theorem mb_bipMatch (V : List ℕ) (adj : ℕ → ℕ → Bool) :
    mb_IsBM V adj (bipMatch V adj) ∧
      ∀ M', mb_IsBM V adj M' → M'.length ≤ bipNu V adj := by
  have claim : ∀ k, mb_IsBM V adj ((augStep V adj)^[k] []) ∧
      (k ≤ ((augStep V adj)^[k] []).length ∨
        ∀ M', mb_IsBM V adj M' → M'.length ≤ ((augStep V adj)^[k] []).length) := by
    intro k
    induction k with
    | zero => exact ⟨⟨by simp, by simp, by simp⟩, Or.inl (Nat.zero_le _)⟩
    | succ k ih =>
      obtain ⟨hB, hor⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hB', hcase⟩ := mb_augStep hB
      refine ⟨hB', ?_⟩
      rcases hcase with hlen | ⟨hmax, heq⟩
      · rcases hor with h | h
        · left; omega
        · right; intro M' hM'; have := h M' hM'; omega
      · right; rw [heq]; exact hmax
  obtain ⟨hB, hor⟩ := claim V.length
  refine ⟨hB, fun M' hM' => ?_⟩
  unfold bipNu bipMatch
  rcases hor with h | h
  · exact (mb_len_le_V hM').trans h
  · exact h M' hM'

theorem mb_mem_vertsOf {F : Finset (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ F) :
    e.1 ∈ vertsOf F ∧ e.2 ∈ vertsOf F := by
  unfold vertsOf
  simp only [Finset.mem_sort, Finset.mem_union, Finset.mem_image]
  exact ⟨Or.inl ⟨e, he, rfl⟩, Or.inr ⟨e, he, rfl⟩⟩

theorem mb_core_mem {E : Finset (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ coreE E) :
    e ∈ E ∧ e.1 ≠ e.2 ∧ e.1 ∉ loopVs E ∧ e.2 ∉ loopVs E := by
  unfold coreE at he
  rw [Finset.mem_filter] at he
  exact ⟨he.1, he.2⟩

theorem mb_loop_mem {E : Finset (ℕ × ℕ)} {x : ℕ} : x ∈ loopVs E ↔ (x, x) ∈ E := by
  unfold loopVs
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, he12⟩, rfl⟩
    have : e = (e.1, e.1) := by ext <;> simp [he12]
    rw [← this]; exact he
  · intro h; exact ⟨(x, x), ⟨h, rfl⟩, rfl⟩

theorem fracMM_matchBound : Gen.MatchBound FracMatch.fracMM := by
  constructor
  · intro E C hC
    set core := coreE E
    set V := vertsOf core
    set adj : ℕ → ℕ → Bool := fun a b => decide ((a, b) ∈ core ∨ (b, a) ∈ core)
    have hLC : loopVs E ⊆ C := by
      intro x hx
      have := hC _ (mb_loop_mem.1 hx)
      rcases this with h | h <;> exact h
    set C' := C \ loopVs E
    have hcard : C.card = C'.card + (loopVs E).card := by
      rw [Finset.card_sdiff_of_subset hLC]
      have := Finset.card_le_card hLC
      omega
    obtain ⟨hB, -⟩ := mb_bipMatch V adj
    set M := bipMatch V adj
    have hcov : ∀ e ∈ M, e.1 ∈ C' ∨ e.2 ∈ C' := by
      intro e he
      have hadj := (hB.1 e he).2.2
      simp only [adj, decide_eq_true_eq] at hadj
      rcases hadj with h | h
      · obtain ⟨hE, -, h1, h2⟩ := mb_core_mem h
        rcases hC _ hE with h' | h'
        · left; exact Finset.mem_sdiff.2 ⟨h', h1⟩
        · right; exact Finset.mem_sdiff.2 ⟨h', h2⟩
      · obtain ⟨hE, -, h1, h2⟩ := mb_core_mem h
        rcases hC _ hE with h' | h'
        · right; exact Finset.mem_sdiff.2 ⟨h', h1⟩
        · left; exact Finset.mem_sdiff.2 ⟨h', h2⟩
    have hs := List.length_eq_length_filter_add (l := M) (fun e => decide (e.1 ∈ C'))
    have h1 : (M.filter (fun e => decide (e.1 ∈ C'))).length ≤ C'.card :=
      mb_len_le _ Prod.fst (hB.2.1.sublist ((List.filter_sublist).map _)) C'
        (fun e he => of_decide_eq_true (List.mem_filter.1 he).2)
    have h2 : (M.filter (fun e => !decide (e.1 ∈ C'))).length ≤ C'.card :=
      mb_len_le _ Prod.snd (hB.2.2.sublist ((List.filter_sublist).map _)) C'
        (fun e he => by
          rw [List.mem_filter] at he
          have : e.1 ∉ C' := by simpa using he.2
          rcases hcov e he.1 with h | h
          · exact absurd h this
          · exact h)
    have hnu : bipNu V adj ≤ 2 * C'.card := by
      show M.length ≤ _
      omega
    unfold fracMM
    change (bipNu V adj + 1) / 2 + (loopVs E).card ≤ C.card
    omega
  · intro E M hME hM
    set core := coreE E
    set V := vertsOf core
    set adj : ℕ → ℕ → Bool := fun a b => decide ((a, b) ∈ core ∨ (b, a) ∈ core)
    set M2 := M.filter (fun e => e ∈ core)
    set M1 := M.filter (fun e => e ∉ core)
    have hsplit : M2.card + M1.card = M.card := Finset.card_filter_add_card_filter_not _
    have hdisj : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
        e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2 := hM
    have hM1 : M1.card ≤ (loopVs E).card := by
      apply Finset.card_le_card_of_injOn (fun e => if e.1 ∈ loopVs E then e.1 else e.2)
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter] at he
        obtain ⟨heM, hnc⟩ := he
        have heE := hME heM
        have : e.1 ∈ loopVs E ∨ e.2 ∈ loopVs E := by
          by_cases h12 : e.1 = e.2
          · left; rw [mb_loop_mem]
            have : e = (e.1, e.1) := by ext <;> simp [h12]
            rw [← this]; exact heE
          · by_contra hc
            push Not at hc
            exact hnc (Finset.mem_filter.2 ⟨heE, h12, hc.1, hc.2⟩)
        rw [Finset.mem_coe]
        dsimp only
        split_ifs with h
        · exact h
        · rcases this with h' | h'
          · exact absurd h' h
          · exact h'
      · intro e he e' he' hf
        rw [Finset.mem_coe, Finset.mem_filter] at he he'
        by_contra hne
        obtain ⟨d1, d2, d3, d4⟩ := hdisj e he.1 e' he'.1 hne
        simp only at hf
        split_ifs at hf <;> simp_all
    have hM2 : 2 * M2.card ≤ bipNu V adj := by
      set D := M2.toList.flatMap (fun e => [(e.1, e.2), (e.2, e.1)])
      have hDlen : D.length = 2 * M2.card := by
        have : ∀ l : List (ℕ × ℕ),
            (l.flatMap (fun e => [(e.1, e.2), (e.2, e.1)])).length = 2 * l.length := by
          intro l; induction l with
          | nil => rfl
          | cons x l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; ring
        rw [this, Finset.length_toList]
      have hcoreM2 : ∀ e ∈ M2.toList, e ∈ core ∧ e ∈ M := by
        intro e he
        rw [Finset.mem_toList, Finset.mem_filter] at he
        exact ⟨he.2, he.1⟩
      have hpw : M2.toList.Pairwise (fun a b => a ≠ b) := (Finset.nodup_toList M2)
      have hD : mb_IsBM V adj D := by
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          simp only [D, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hp
          obtain ⟨e, he, hpe⟩ := hp
          obtain ⟨hcore, -⟩ := hcoreM2 e he
          obtain ⟨hv1, hv2⟩ := mb_mem_vertsOf hcore
          rcases hpe with rfl | rfl
          · exact ⟨hv1, hv2, by simp [adj, hcore]⟩
          · exact ⟨hv2, hv1, by simp [adj, hcore]⟩
        · simp only [D, List.map_flatMap, List.map_cons, List.map_nil]
          rw [List.nodup_flatMap]
          refine ⟨fun e he => ?_, ?_⟩
          · have := (mb_core_mem (hcoreM2 e he).1).2.1
            simp [this]
          · refine hpw.imp_of_mem ?_
            intro a b ha hb hab
            obtain ⟨d1, d2, d3, d4⟩ := hdisj a (hcoreM2 a ha).2 b (hcoreM2 b hb).2 hab
            intro x hx1 hx2
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx1 hx2
            rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> subst h1 <;> omega
        · simp only [D, List.map_flatMap, List.map_cons, List.map_nil]
          rw [List.nodup_flatMap]
          refine ⟨fun e he => ?_, ?_⟩
          · have := (mb_core_mem (hcoreM2 e he).1).2.1
            simp [Ne.symm this]
          · refine hpw.imp_of_mem ?_
            intro a b ha hb hab
            obtain ⟨d1, d2, d3, d4⟩ := hdisj a (hcoreM2 a ha).2 b (hcoreM2 b hb).2 hab
            intro x hx1 hx2
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx1 hx2
            rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> subst h1 <;> omega
      have := (mb_bipMatch V adj).2 D hD
      omega
    unfold fracMM
    change M.card ≤ (bipNu V adj + 1) / 2 + (loopVs E).card
    omega

end ShiAuthentication.BA.Poly


