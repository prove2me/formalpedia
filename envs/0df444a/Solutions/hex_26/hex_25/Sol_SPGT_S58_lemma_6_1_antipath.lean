-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_antipath
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:58.883996+00:00
-- url     : https://prove2.me/submissions/e57a3c58-f776-4c4e-bed0-1b04bb6eb397

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT


theorem S58e_shortcut {α : Type*} (R : α → α → Prop) (L : List α) (hc : L.IsChain R)
    (i j : ℕ) (hij : i < j) (hj : j < L.length) (hadj : R L[i] L[j]) :
    let L' := L.take (i + 1) ++ L.drop j
    L'.IsChain R ∧ L'.length + (j - i - 1) = L.length ∧ L'.head? = L.head? ∧
      L'.getLast? = L.getLast? ∧ ∀ x ∈ L', x ∈ L := by
  intro L'
  have hi : i < L.length := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨hc.take _, hc.drop _, ?_⟩
    intro x hx y hy
    rw [List.getLast?_take] at hx
    simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hi, Option.mem_def] at hx
    split_ifs at hx with hh
    · omega
    · rw [List.head?_drop, List.getElem?_eq_getElem hj, Option.mem_def, Option.some.injEq] at hy
      simp only [Option.some_or, Option.some.injEq] at hx
      subst hx; subst hy; exact hadj
  · simp only [L', List.length_append, List.length_take, List.length_drop]; omega
  · simp only [L']
    rw [List.head?_append, List.head?_take]
    rcases L with _ | ⟨a, t⟩
    · simp at hi
    · simp
  · simp only [L']
    rw [List.getLast?_append]
    have : (L.drop j).getLast? = L.getLast? := by
      rw [List.getLast?_drop]; simp; omega
    rw [this]
    rcases h : L.getLast? with _ | x
    · simp_all
    · simp
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h

open StrongPerfectGraph.Main in
theorem S58e_exists_induced {V : Type*} (H : SimpleGraph V) (T : Set V) (a b : V) (L0 : List V)
    (hc : L0.IsChain H.Adj) (hh : L0.head? = some a) (hl : L0.getLast? = some b)
    (hT : ∀ x ∈ L0, x ∈ T) :
    ∃ L, IsInducedPath H L ∧ L.head? = some a ∧ L.getLast? = some b ∧ ∀ x ∈ L, x ∈ T := by
  classical
  let P : ℕ → Prop := fun n => ∃ L : List V, L.IsChain H.Adj ∧ L.head? = some a ∧
    L.getLast? = some b ∧ (∀ x ∈ L, x ∈ T) ∧ L.length = n
  have hP : ∃ n, P n := ⟨_, L0, hc, hh, hl, hT, rfl⟩
  obtain ⟨L, hcL, hhL, hlL, hTL, hlen⟩ := Nat.find_spec hP
  have hmin : ∀ L' : List V, L'.IsChain H.Adj → L'.head? = some a → L'.getLast? = some b →
      (∀ x ∈ L', x ∈ T) → L.length ≤ L'.length := by
    intro L' h1 h2 h3 h4
    rw [hlen]; exact Nat.find_min' hP ⟨L', h1, h2, h3, h4, rfl⟩
  have hne : L ≠ [] := by rintro rfl; simp at hhL
  -- no chords
  have nochord : ∀ i j (hij : i < j) (hj : j < L.length), j ≠ i + 1 → ¬ H.Adj L[i] L[j] := by
    intro i j hij hj hji hadj
    obtain ⟨c1, c2, c3, c4, c5⟩ := S58e_shortcut H.Adj L hcL i j hij hj hadj
    have := hmin _ c1 (c3.trans hhL) (c4.trans hlL) (fun x hx => hTL x (c5 x hx))
    omega
  have hnd : L.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro x y hxy
    by_contra hne'
    have key : ∀ i j (hij : i < j) (hj : j < L.length), L[i] = L[j] → False := by
      intro i j hij hj heq
      by_cases hj1 : j + 1 < L.length
      · have hadj : H.Adj L[i] L[j + 1] := by
          rw [heq]; exact List.isChain_iff_getElem.1 hcL j hj1
        exact nochord i (j + 1) (by omega) hj1 (by omega) hadj
      · have hjl : j + 1 = L.length := by omega
        by_cases hji : j = i + 1
        · have hadj : H.Adj L[i] L[i + 1] := List.isChain_iff_getElem.1 hcL i (by omega)
          simp only [hji] at heq
          rw [heq] at hadj; exact H.loopless.irrefl _ hadj
        · -- take (i+1)
          have h1 := hcL.take (i + 1)
          have h2 : (L.take (i + 1)).head? = some a := by
            rw [List.head?_take]; simp; exact hhL
          have hb : L[j] = b := by
            rw [List.getLast?_eq_getElem?] at hlL
            have e : L.length - 1 = j := by omega
            rw [e, List.getElem?_eq_getElem hj] at hlL
            exact Option.some.inj hlL
          have h3 : (L.take (i + 1)).getLast? = some b := by
            rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
              List.getElem?_eq_getElem (by omega), Option.some_or, heq, hb]
          have := hmin _ h1 h2 h3 (fun x hx => hTL x (List.mem_of_mem_take hx))
          simp at this; omega
    rcases Nat.lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with h | h
    · exact key x y h y.2 (by simpa using hxy)
    · exact key y x h x.2 (by simpa using hxy.symm)
  refine ⟨L, ⟨hne, hnd, ?_⟩, hhL, hlL, hTL⟩
  intro i j
  constructor
  · intro hadj
    by_contra hc'
    push Not at hc'
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact nochord i j h j.2 (by omega) (by simpa using hadj)
    · have : i = j := Fin.ext h
      subst this; exact H.loopless.irrefl _ hadj
    · exact nochord j i h i.2 (by omega) (by simpa using hadj.symm)
  · rintro (h | h)
    · have := List.isChain_iff_getElem.1 hcL i (by omega)
      simpa [← h] using this
    · have := List.isChain_iff_getElem.1 hcL j (by omega)
      simpa [← h] using this.symm


open StrongPerfectGraph.Main in
theorem S58e_inner {V : Type*} (H : SimpleGraph V) (L : List V) (hL : IsInducedPath H L)
    (h3 : 3 ≤ L.length) :
    IsInducedPath H L.tail.dropLast ∧ L.tail.dropLast.length + 2 = L.length ∧
      ∀ k (hk : k < L.tail.dropLast.length), L.tail.dropLast[k] = L[k + 1]'(by simp at hk; omega) := by
  have hlen : L.tail.dropLast.length + 2 = L.length := by simp; omega
  have hget : ∀ k (hk : k < L.tail.dropLast.length), L.tail.dropLast[k] = L[k + 1]'(by omega) := by
    intro k hk; simp [List.getElem_dropLast, List.getElem_tail]
  refine ⟨⟨?_, ?_, ?_⟩, hlen, hget⟩
  · intro h; rw [h] at hlen; simp at hlen; omega
  · exact (hL.2.1.sublist (List.tail_sublist L)).sublist (List.dropLast_sublist _)
  · intro i j
    have := hL.2.2 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
    simp only [List.get_eq_getElem] at this ⊢
    rw [hget i i.2, hget j j.2, this]; omega

theorem S58e_head_of {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (hR : IsAppearance J G R) (u v : W) (huv : J.Adj u v) (a : V) (hN : a ∈ appN J R u)
    (hS : a ∈ R u v) : (R u v).head? = some a := by
  obtain ⟨x, hux, hx⟩ := hN
  by_cases hxv : x = v
  · subst hxv; exact hx
  · exfalso
    have hne : s(u, v) ≠ s(u, x) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
      · exact hxv h.symm
      · exact hux.ne h
    exact hR.2.1 u v u x huv hux hne a hS (List.mem_of_head? hx)

theorem S58e_sat_fail {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) (u v w : W)
    (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) (a b : V)
    (ha : (R u v).head? = some a) (hb : (R u w).head? = some b) (Z : Set V) (haZ : a ∉ Z)
    (hbZ : b ∉ Z) : ¬ Saturates J (appS R) (appN J R) Z := by
  intro hs
  apply hvw
  apply hs u v w huv huw
  · intro h; exact haZ (h ⟨⟨v, huv, ha⟩, List.mem_of_head? ha⟩)
  · intro h; exact hbZ (h ⟨⟨w, huw, hb⟩, List.mem_of_head? hb⟩)

theorem S58e_reach_of_chain {V : Type*} (H : SimpleGraph V) (S : Set V) :
    ∀ (P : List V), P.IsChain H.Adj → ∀ (hS : ∀ x ∈ P, x ∈ S),
      ∀ a (ha : a ∈ P) b (hb : b ∈ P), (H.induce S).Reachable ⟨a, hS a ha⟩ ⟨b, hS b hb⟩
  | [], _, _, a, ha, _, _ => by simp at ha
  | [x], _, hS, a, ha, b, hb => by
    simp at ha hb; subst ha; subst hb; rfl
  | x :: y :: t, hc, hS, a, ha, b, hb => by
    rw [List.isChain_cons_cons] at hc
    have ih := S58e_reach_of_chain H S (y :: t) hc.2 (fun z hz => hS z (List.mem_cons_of_mem _ hz))
    have hxy : (H.induce S).Reachable ⟨x, hS x (by simp)⟩ ⟨y, hS y (by simp)⟩ :=
      SimpleGraph.Adj.reachable (by simpa using hc.1)
    have key : ∀ c (hc' : c ∈ x :: y :: t), (H.induce S).Reachable ⟨x, hS x (by simp)⟩ ⟨c, hS c hc'⟩ := by
      intro c hc'
      rcases List.mem_cons.1 hc' with rfl | hc''
      · rfl
      · exact hxy.trans (ih y (by simp) c hc'')
    exact (key a ha).symm.trans (key b hb)


open StrongPerfectGraph.Main in
theorem S58e_conn_of_chain' {V : Type*} (H : SimpleGraph V) (P : List V) (hP : IsInducedPath H P) :
    IsConnectedSet H {y | y ∈ P} := by
  have hc : P.IsChain H.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have := (hP.2.2 ⟨i, by omega⟩ ⟨i + 1, hi⟩).2 (Or.inl rfl)
    simpa using this
  have key : ∀ (P : List V), P.IsChain H.Adj → ∀ (hS : ∀ x ∈ P, x ∈ {y | y ∈ P}) a (ha : a ∈ P), True := fun _ _ _ _ _ => trivial
  intro u hu v hv
  exact S58e_reach_of_chain H {y | y ∈ P} P hc (fun x hx => hx) u hu v hv

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (hY : IsConnectedSet Gᶜ Y) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hmin : ∀ Z : Set V, Z ⊆ Y → Z ≠ Y → IsConnectedSet Gᶜ Z →
      Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Z}) :
    ∃ Q : List V, IsInducedPath Gᶜ Q ∧ 2 ≤ Q.length ∧ ∀ y, y ∈ Y ↔ y ∈ Q := by
  classical
  -- a non-saturated branch vertex
  have hX' := hX
  unfold Saturates at hX'
  push Not at hX'
  obtain ⟨u, v, w, huv, huw, hnv, hnw, hvw⟩ := hX'
  obtain ⟨a, ⟨haN, haS⟩, haX⟩ := Set.not_subset.1 hnv
  obtain ⟨b, ⟨hbN, hbS⟩, hbX⟩ := Set.not_subset.1 hnw
  have ha := S58e_head_of J G R hR u v huv a haN haS
  have hb := S58e_head_of J G R hR u w huw b hbN hbS
  have hab : G.Adj a b := ((hR.2.2.2.1 u v w huv huw hvw a haS b hbS).2 ⟨ha, hb⟩)
  have hsv : ∀ x, x ∈ Y → ∀ u' v', J.Adj u' v' → x ∉ R u' v' := by
    intro x hx u' v' h hm; exact (hYm x hx).1 ⟨u', v', h, hm⟩
  have haY : a ∉ Y := fun h => hsv a h u v huv haS
  have hbY : b ∉ Y := fun h => hsv b h u w huw hbS
  -- witnesses of non-completeness
  have hna : ∃ y ∈ Y, ¬ G.Adj a y := by
    by_contra h; push Not at h; exact haX h
  have hnb : ∃ y ∈ Y, ¬ G.Adj b y := by
    by_contra h; push Not at h; exact hbX h
  obtain ⟨y, hy, hay⟩ := hna
  obtain ⟨y', hy', hby'⟩ := hnb
  -- an initial antiwalk a - Y - b
  obtain ⟨p⟩ := hY y hy y' hy'
  let M : List V := p.support.map Subtype.val
  have hMc : M.IsChain Gᶜ.Adj := by
    have := p.isChain_adj_support
    exact (List.isChain_map _).2 (this.imp (fun x y h => by simpa using h))
  have hMh : M.head? = some y := by
    simp only [M, List.head?_map, List.head?_eq_head p.support_ne_nil, SimpleGraph.Walk.head_support]
    rfl
  have hMl : M.getLast? = some y' := by
    simp only [M, List.getLast?_map, List.getLast?_eq_getLast p.support_ne_nil,
      SimpleGraph.Walk.getLast_support]
    rfl
  have hMY : ∀ x ∈ M, x ∈ Y := by
    intro x hx; simp only [M, List.mem_map] at hx; obtain ⟨z, -, rfl⟩ := hx; exact z.2
  let L0 : List V := a :: (M ++ [b])
  have hL0c : L0.IsChain Gᶜ.Adj := by
    simp only [L0]
    rcases hM : M with _ | ⟨m, t⟩
    · rw [hM] at hMh; simp at hMh
    · rw [hM] at hMh hMc hMl
      simp only [List.head?_cons, Option.some.injEq] at hMh
      subst hMh
      rw [List.cons_append, List.isChain_cons_cons]
      refine ⟨⟨fun h => haY (h ▸ hy), hay⟩, ?_⟩
      rw [← List.cons_append, List.isChain_append]
      refine ⟨hMc, by simp, ?_⟩
      intro x hx z hz
      rw [hMl] at hx; simp at hx hz; subst hx; subst hz
      exact ⟨fun h => hbY (h ▸ hy'), fun h => hby' h.symm⟩
  obtain ⟨L, hL, hLh, hLl, hLT⟩ := S58e_exists_induced Gᶜ (Y ∪ {a, b}) a b L0 hL0c (by simp [L0])
    (by rw [show L0 = (a :: M) ++ [b] from rfl, List.getLast?_concat]) (by
      intro x hx
      simp only [L0, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | hx | rfl
      · simp
      · exact Or.inl (hMY x hx)
      · simp)
  -- L has length ≥ 3
  have hL3 : 3 ≤ L.length := by
    by_contra hlt
    push Not at hlt
    rcases L with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, t⟩⟩⟩
    · exact hL.1 rfl
    · simp at hLh hLl; subst hLh; subst hLl; exact G.loopless.irrefl _ hab
    · simp at hLh hLl; subst hLh; subst hLl
      have := (hL.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩).2 (Or.inl rfl)
      exact this.2 hab
    · simp only [List.length_cons] at hlt; omega
  obtain ⟨hQ, hQlen, hQget⟩ := S58e_inner Gᶜ L hL hL3
  have hQl' : L.tail.dropLast.length + 2 = L.length := hQlen
  set Q := L.tail.dropLast with hQdef
  have hQQ : Q.length + 2 = L.length := hQl'
  have hL0 : L[0]'(by omega) = a := by
    rcases L with _ | ⟨l0, t⟩
    · simp at hL3
    · simpa using hLh
  have hLlast : L[L.length - 1]'(by omega) = b := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hLl
    exact Option.some.inj hLl
  have hQmemL : ∀ k (hk : k < Q.length), Q[k] ∈ Y := by
    intro k hk
    rw [hQget k hk]
    have hm := hLT _ (List.getElem_mem (l := L) (n := k + 1) (by omega))
    rcases hm with hm | hm
    · exact hm
    · exfalso
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      have hnd := hL.2.1
      rcases hm with hm | hm
      · rw [← hL0] at hm
        have := (List.Nodup.getElem_inj_iff hnd).1 hm
        omega
      · rw [← hLlast] at hm
        have := (List.Nodup.getElem_inj_iff hnd).1 hm
        omega
  have hQY : ∀ x ∈ Q, x ∈ Y := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact hQmemL k hk
  -- a, b are not complete to V(Q)
  have hQpos : 0 < Q.length := by omega
  have haQ : ¬ G.Adj a (Q[0]'hQpos) := by
    rw [hQget 0 hQpos]
    have := (hL.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩).2 (Or.inl rfl)
    simp only [List.get_eq_getElem] at this
    rw [hL0] at this
    exact this.2
  have hbQ : ¬ G.Adj b (Q[Q.length - 1]'(by omega)) := by
    rw [hQget (Q.length - 1) (by have : Q.length = L.tail.dropLast.length := rfl; omega)]
    have := (hL.2.2 ⟨L.length - 1, by omega⟩ ⟨Q.length - 1 + 1, by omega⟩).2 (Or.inr (by simp only [Fin.val_mk]; omega))
    simp only [List.get_eq_getElem] at this
    rw [hLlast] at this
    exact this.2
  have hnotsat : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q}} := by
    apply S58e_sat_fail J R u v w huv huw hvw a b ha hb
    · intro h; exact haQ (h _ (List.getElem_mem _))
    · intro h; exact hbQ (h _ (List.getElem_mem _))
  have hQeq : {y | y ∈ Q} = Y := by
    by_contra hne
    exact hnotsat (hmin _ (fun x hx => hQY x hx) hne
      (S58e_conn_of_chain' Gᶜ Q hQ))
  refine ⟨Q, hQ, ?_, fun x => by rw [← hQeq]; rfl⟩
  by_contra h2
  push Not at h2
  have hQ1 : Q.length = 1 := by omega
  obtain ⟨q, hq⟩ : ∃ q, Q = [q] := by
    rcases hQq : Q with _ | ⟨q, _ | ⟨q', t⟩⟩
    · rw [hQq] at hQ1; simp at hQ1
    · exact ⟨q, rfl⟩
    · rw [hQq] at hQ1; simp at hQ1
  have hqY : q ∈ Y := by rw [← hQeq, hq]; simp
  apply hX
  have hset : {x | IsCompleteTo G x Y} = {x | G.Adj q x} := by
    ext x
    simp only [Set.mem_setOf_eq, IsCompleteTo]
    rw [← hQeq, hq]
    constructor
    · intro h; exact (h q (by simp)).symm
    · intro h z hz; simp at hz; subst hz; exact h.symm
  rw [hset]
  exact (hYm q hqY).2
