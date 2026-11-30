-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_even_claim8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:11:08.130001+00:00
-- url     : https://prove2.me/submissions/0840e660-30f7-44e7-9280-15e56ba2ebb4

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S61eL
open StrongPerfectGraph
section basics
variable {V : Type*}
theorem lt_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : t < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
theorem mem_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : y ∈ l :=
  List.mem_of_getElem? h
theorem nd_idx {l : List V} (hnd : l.Nodup) {a b : ℕ} {y : V} (ha : l[a]? = some y)
    (hb : l[b]? = some y) : a = b :=
  (List.getElem?_inj (lt_of_get ha) hnd).1 (ha.trans hb.symm)
theorem ip_adj {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {a b : ℕ} {y z : V}
    (ha : p[a]? = some y) (hb : p[b]? = some z) : G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a) := by
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  rw [List.getElem?_eq_getElem hal] at ha
  rw [List.getElem?_eq_getElem hbl] at hb
  have := hp.2.2 ⟨a, hal⟩ ⟨b, hbl⟩
  simp only [List.get_eq_getElem] at this
  rw [← Option.some_inj.mp ha, ← Option.some_inj.mp hb]
  exact this
theorem ip_of {G : SimpleGraph V} {p : List V} (hne : p ≠ []) (hnd : p.Nodup)
    (h : ∀ a b y z, p[a]? = some y → p[b]? = some z → (G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a))) :
    Main.IsInducedPath G p := by
  refine ⟨hne, hnd, fun x y => ?_⟩
  simp only [List.get_eq_getElem]
  exact h x y _ _ (List.getElem?_eq_getElem x.2) (List.getElem?_eq_getElem y.2)
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {n : ℕ} (hn : 1 ≤ n) :
    Main.IsInducedPath G (p.take n) := by
  refine ip_of ?_ (hp.2.1.sublist (List.take_sublist _ _)) ?_
  · intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · exact hp.1 h
  · intro a b y z ha hb
    rw [List.getElem?_take] at ha hb
    split_ifs at ha hb
    exact ip_adj hp ha hb
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {n : ℕ}
    (hn : n < p.length) : Main.IsInducedPath G (p.drop n) := by
  refine ip_of ?_ (hp.2.1.sublist (List.drop_sublist _ _)) ?_
  · intro h
    rw [List.drop_eq_nil_iff] at h
    omega
  · intro a b y z ha hb
    rw [List.getElem?_drop] at ha hb
    rw [ip_adj hp ha hb]
    omega
theorem ip_rev {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) :
    Main.IsInducedPath G p.reverse := by
  refine ip_of (by simpa using hp.1) (List.nodup_reverse.2 hp.2.1) ?_
  intro a b y z ha hb
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  simp only [List.length_reverse] at hal hbl
  rw [List.getElem?_reverse hal] at ha
  rw [List.getElem?_reverse hbl] at hb
  rw [ip_adj hp ha hb]
  omega
theorem ip_tail {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    (hne : p ≠ []) : Main.IsInducedPath G p := by
  have := ip_drop hp (n := 1) (by simp; exact List.length_pos_iff.2 hne)
  simpa using this
theorem ip_head_adj {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    {x : V} (hx : p.head? = some x) : G.Adj v x := by
  rw [List.head?_eq_getElem?] at hx
  exact (ip_adj hp (a := 0) (b := 1) (by simp) (by simpa using hx)).2 (Or.inl rfl)
theorem ip_head_nadj {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    {x : V} (hx : x ∈ p) (hx' : p.head? ≠ some x) : ¬ G.Adj v x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [ip_adj hp (a := 0) (b := i + 1) (by simp) (by simp [List.getElem?_eq_getElem hi])]
  intro h
  rcases h with h | h
  · apply hx'
    have : i = 0 := by omega
    subst this
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
  · omega
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : Main.IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    Main.IsInducedPath G (w :: l) := by
  refine ip_of (by simp) (List.nodup_cons.2 ⟨hw, h.2.1⟩) ?_
  intro a b y z ha hb
  rcases a with _ | a <;> rcases b with _ | b
  · simp at ha hb; subst ha; subst hb; simp
  · simp at ha hb; subst ha
    rw [hadj z (mem_of_get hb), List.head?_eq_getElem?]
    constructor
    · intro h0
      have := nd_idx h.2.1 hb h0
      omega
    · intro h0
      have : b = 0 := by omega
      subst this; exact hb
  · simp at ha hb; subst hb
    rw [G.adj_comm, hadj y (mem_of_get ha), List.head?_eq_getElem?]
    constructor
    · intro h0
      have := nd_idx h.2.1 ha h0
      omega
    · intro h0
      have : a = 0 := by omega
      subst this; exact ha
  · simp at ha hb
    rw [ip_adj h ha hb]
    omega
theorem two_le_of_ne {l : List V} {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z)
    (hne : x ≠ z) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hx
  · simp at hx hz; exact absurd (hx.symm.trans hz) hne
  · simp
end basics
section lib3
variable {V : Type*} {G : SimpleGraph V}
theorem ip_snoc {l : List V} {w : V} (h : Main.IsInducedPath G l) (hw : w ∉ l)
    (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) : Main.IsInducedPath G (l ++ [w]) := by
  have := ip_rev (ip_cons (ip_rev h) (by simpa using hw) (fun x hx => by
    rw [List.head?_reverse, G.adj_comm]; exact hadj x (List.mem_reverse.1 hx)))
  simpa using this
theorem list_apex (hG : Main.IsBerge G) {L : List V} (hL : Main.IsInducedPath G L)
    (h3 : 3 ≤ L.length) {x z : V} (hx : L.head? = some x) (hz : L.getLast? = some z) {v : V}
    (hv : v ∉ L) (hadj : ∀ w ∈ L, (G.Adj v w ↔ w = x ∨ w = z)) : Even (L.length - 1) := by
  have hIP := SPGT.RR.IP_of_isInducedPath hL x
  have hmem : ∀ t, t ≤ L.length - 1 → L.getD t x ∈ L := by
    intro t ht
    rw [SPGT.RR.getD_eq_getElem' x (by omega)]
    exact List.getElem_mem _
  have hq0 : L.getD 0 x = x := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := 0) x (by omega)
    rw [← List.head?_eq_getElem?, hx] at this
    exact (Option.some_inj.mp this).symm
  have hql : L.getD (L.length - 1) x = z := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := L.length - 1) x (by omega)
    rw [← List.getLast?_eq_getElem?, hz] at this
    exact (Option.some_inj.mp this).symm
  refine SPGT.RR.apex_even hG.1 hIP (by omega) v ?_ ?_ ?_ ?_
  · intro t ht h
    exact hv (h ▸ hmem t ht)
  · rw [hq0, hadj x (by rw [← hq0]; exact hmem 0 (by omega))]
    exact Or.inl rfl
  · rw [hql, hadj z (by rw [← hql]; exact hmem _ le_rfl)]
    exact Or.inr rfl
  · intro t h0 hl hA
    rw [hadj _ (hmem t (by omega))] at hA
    rcases hA with hA | hA
    · have := hIP.inj t 0 (by omega) (by omega) (hA.trans hq0.symm)
      omega
    · have := hIP.inj t _ (by omega) le_rfl (hA.trans hql.symm)
      omega
end lib3
end SPGT.S61eL
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ3 : 3 ≤ Q.length) (heven : Even (Q.length - 1))
    (h₁ h₂ : V) (hc₁ : ∀ y ∈ Q.tail, G.Adj h₁ y) (hn₁ : ∃ y ∈ Q, ¬ G.Adj h₁ y)
    (hc₂ : ∀ y ∈ Q.dropLast, G.Adj h₂ y) (hn₂ : ∃ y ∈ Q, ¬ G.Adj h₂ y) :
    G.Adj h₁ h₂ := by
  classical
  have hGc : IsBerge Gᶜ := ⟨hG.2, by simpa [compl_compl] using hG.1⟩
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hQ.1
  have hnd := hQ.2.1
  have hdl : (a :: t).dropLast ++ [(a :: t).getLast (by simp)] = a :: t := List.dropLast_append_getLast _
  set z := (a :: t).getLast (by simp) with hz
  have hzl : (a :: t).getLast? = some z := List.getLast?_eq_some_getLast (by simp)
  obtain ⟨b, t', rfl⟩ : ∃ b t', t = b :: t' := by
    rcases t with _ | ⟨b, t'⟩
    · simp at hQ3
    · exact ⟨b, t', rfl⟩
  have hab : Gᶜ.Adj a b := SPGT.S61eL.ip_head_adj hQ (by simp)
  obtain ⟨y₁, hy₁, hny₁⟩ := hn₁
  have hy₁a : y₁ = a := by
    rcases List.mem_cons.1 hy₁ with h | h
    · exact h
    · exact absurd (hc₁ y₁ h) hny₁
  subst hy₁a
  have h1a : ¬ G.Adj h₁ y₁ := hny₁
  have h1Q : h₁ ∉ y₁ :: b :: t' := by
    intro hm
    rcases List.mem_cons.1 hm with h | h
    · subst h
      exact (SimpleGraph.compl_adj G _ _).1 hab |>.2 (hc₁ b (by simp))
    · exact SimpleGraph.irrefl G (hc₁ h₁ h)
  obtain ⟨y₂, hy₂, hny₂⟩ := hn₂
  have hy₂z : y₂ = z := by
    rw [← hdl] at hy₂
    rcases List.mem_append.1 hy₂ with h | h
    · exact absurd (hc₂ y₂ h) hny₂
    · simpa using h
  subst hy₂z
  have hy₁dl : y₁ ∈ (y₁ :: b :: t').dropLast := by simp
  have h2Q : h₂ ∉ y₁ :: b :: t' := by
    intro hm
    rw [← hdl] at hm
    rcases List.mem_append.1 hm with h | h
    · exact SimpleGraph.irrefl G (hc₂ h₂ h)
    · rw [List.mem_singleton] at h
      have hQr := SPGT.S61eL.ip_rev hQ
      have hrev : (y₁ :: b :: t').reverse = z :: ((y₁ :: b :: t').dropLast).reverse := by
        conv_lhs => rw [← hdl]
        simp
      rw [hrev] at hQr
      obtain ⟨c, hc⟩ : ∃ c, ((y₁ :: b :: t').dropLast).reverse.head? = some c := by
        rcases hh : ((y₁ :: b :: t').dropLast).reverse with _ | ⟨c, l⟩
        · exfalso
          have : ((y₁ :: b :: t').dropLast).reverse.length = 0 := by rw [hh]; rfl
          simp at this
        · exact ⟨c, rfl⟩
      have hcadj : Gᶜ.Adj z c := SPGT.S61eL.ip_head_adj hQr hc
      have hcdl : c ∈ (y₁ :: b :: t').dropLast := List.mem_reverse.1 (List.mem_of_head? hc)
      rw [← h] at hcadj
      exact ((SimpleGraph.compl_adj G _ _).1 hcadj).2 (hc₂ c hcdl)
  have h12 : h₁ ≠ h₂ := by
    intro he
    rw [← he] at hc₂
    exact h1a (hc₂ y₁ hy₁dl)
  by_contra hn12
  have hc12 : Gᶜ.Adj h₁ h₂ := (SimpleGraph.compl_adj G _ _).2 ⟨h12, hn12⟩
  have hL : IsInducedPath Gᶜ ((y₁ :: b :: t') ++ [h₂]) := by
    refine SPGT.S61eL.ip_snoc hQ h2Q ?_
    intro x hx
    rw [hzl, Option.some_inj]
    constructor
    · intro hxa
      by_contra hxz
      have hxdl : x ∈ (y₁ :: b :: t').dropLast := by
        rw [← hdl] at hx
        rcases List.mem_append.1 hx with h | h
        · exact h
        · exact absurd (by simpa using h) (Ne.symm hxz)
      exact ((SimpleGraph.compl_adj G _ _).1 hxa).2 ((hc₂ x hxdl).symm)
    · intro hxz
      subst hxz
      refine (SimpleGraph.compl_adj G _ _).2 ⟨fun he => h2Q (he ▸ hx), fun ha => hny₂ ha.symm⟩
  have hev := SPGT.S61eL.list_apex hGc hL (by simp only [List.length_append, List.length_cons] at hQ3 ⊢; omega)
    (x := y₁) (z := h₂) (by simp) (by rw [List.getLast?_append]; simp) (v := h₁)
    (by
      intro hm
      rcases List.mem_append.1 hm with h | h
      · exact h1Q h
      · exact h12 (List.mem_singleton.1 h)) (by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · constructor
        · intro hwa
          rcases List.mem_cons.1 hw with h | h
          · exact Or.inl h
          · exact absurd (hc₁ w h) ((SimpleGraph.compl_adj G _ _).1 hwa).2
        · rintro (h | h)
          · subst h
            exact (SimpleGraph.compl_adj G _ _).2 ⟨fun he => h1Q (he ▸ hw), h1a⟩
          · exact absurd (h ▸ hw) h2Q
      · rw [List.mem_singleton] at hw
        subst hw
        exact ⟨fun _ => Or.inr rfl, fun _ => hc12⟩)
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hev
  obtain ⟨k, hk⟩ := heven
  obtain ⟨m, hm⟩ := hev
  omega
