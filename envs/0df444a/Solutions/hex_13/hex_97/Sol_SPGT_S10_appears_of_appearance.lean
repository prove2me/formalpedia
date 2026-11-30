-- Prove2me | solution 1 for SPGT.S10.appears_of_appearance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:36:26.320319+00:00
-- url     : https://prove2.me/submissions/a3cac438-bf9e-42ce-98c5-efc219fbfb73

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
open StrongPerfectGraph.Main SPGT
set_option linter.unusedVariables false
namespace SPGT.S10B
variable {V : Type*}
theorem nd_idx {α : Type*} {l : List α} (hnd : l.Nodup) {a b : ℕ} {y : α} (ha : l[a]? = some y)
    (hb : l[b]? = some y) : a = b := by
  have hal : a < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at ha; exact absurd ha (by simp)
  exact (List.getElem?_inj hal hnd).1 (ha.trans hb.symm)
def node (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) (u : ℕ) : Fin 4 ⊕ V :=
  if u = 0 then Sum.inl i else if h : u < (P i j).length then Sum.inr ((P i j)[u - 1]) else Sum.inl j
def trk (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) : List (Fin 4 ⊕ V) :=
  (List.range ((P i j).length + 1)).map (node P i j)
theorem trk_get (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) (t : ℕ) (x : Fin 4 ⊕ V) :
    (trk P i j)[t]? = some x ↔ t ≤ (P i j).length ∧ node P i j t = x := by
  simp only [trk, List.getElem?_map]
  by_cases h : t < (P i j).length + 1
  · simp [h]; omega
  · simp [h]; omega
theorem trk_length (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) :
    (trk P i j).length = (P i j).length + 1 := by simp [trk]
theorem mem_trk (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) (x : Fin 4 ⊕ V) :
    x ∈ trk P i j ↔ ∃ u, u ≤ (P i j).length ∧ node P i j u = x := by
  simp only [trk, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, by omega, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, by omega, rfl⟩
theorem node_zero (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) : node P i j 0 = Sum.inl i := by
  simp [node]
theorem node_last (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) (h : (P i j) ≠ []) :
    node P i j (P i j).length = Sum.inl j := by
  have : (P i j).length ≠ 0 := by simpa using h
  simp [node, this]
theorem node_mid (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) (u : ℕ) (h0 : 0 < u)
    (h1 : u < (P i j).length) : node P i j u = Sum.inr ((P i j)[u - 1]) := by
  simp [node, h1, Nat.pos_iff_ne_zero.mp h0]
theorem node_inl (P : Fin 4 → Fin 4 → List V) (i j k : Fin 4) (u : ℕ) (hu : u ≤ (P i j).length)
    (h : node P i j u = Sum.inl k) : (u = 0 ∧ k = i) ∨ (u = (P i j).length ∧ k = j) := by
  unfold node at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Sum.inl.inj h).symm⟩
  · exact Or.inr ⟨by omega, (Sum.inl.inj h).symm⟩
theorem node_inr (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) (u : ℕ) (y : V)
    (h : node P i j u = Sum.inr y) : 0 < u ∧ u < (P i j).length ∧ (P i j)[u - 1]? = some y := by
  unfold node at h
  split_ifs at h with h1 h2
  · refine ⟨by omega, h2, ?_⟩
    rw [List.getElem?_eq_getElem (by omega)]
    exact congrArg some (Sum.inr.inj h)
theorem node_inj (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) (hij : i ≠ j) (hnd : (P i j).Nodup)
    (hne : P i j ≠ []) (u u' : ℕ) (hu : u ≤ (P i j).length) (hu' : u' ≤ (P i j).length)
    (h : node P i j u = node P i j u') : u = u' := by
  rcases hx : node P i j u with k | y
  · rw [hx] at h
    rcases node_inl P i j k u hu hx with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases node_inl P i j k u' hu' h.symm with ⟨c, d⟩ | ⟨c, d⟩
    · omega
    · exact absurd (b.symm.trans d) hij
    · exact absurd (d.symm.trans b) hij
    · omega
  · rw [hx] at h
    obtain ⟨a1, a2, a3⟩ := node_inr P i j u y hx
    obtain ⟨b1, b2, b3⟩ := node_inr P i j u' y h.symm
    have := nd_idx hnd a3 b3
    omega
theorem ip_adj {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {a b : ℕ} {y z : V}
    (ha : p[a]? = some y) (hb : p[b]? = some z) : G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a) := by
  have hal : a < p.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at ha; exact absurd ha (by simp)
  have hbl : b < p.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hb; exact absurd hb (by simp)
  rw [List.getElem?_eq_getElem hal] at ha
  rw [List.getElem?_eq_getElem hbl] at hb
  have := hp.2.2 ⟨a, hal⟩ ⟨b, hbl⟩
  simp only [List.get_eq_getElem] at this
  rw [← Option.some_inj.mp ha, ← Option.some_inj.mp hb]
  exact this
def endAt (P : Fin 4 → Fin 4 → List V) (i j : Fin 4) (t : ℕ) (r : Fin 4) : Prop :=
  (t = 0 ∧ r = i) ∨ (t + 1 = (P i j).length ∧ r = j)
def oth (i j r : Fin 4) : Fin 4 := if r = i then j else i
section App
variable {G : SimpleGraph V} {P : Fin 4 → Fin 4 → List V}
theorem A_ip (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j : Fin 4} (h : i ≠ j) :
    IsInducedPath G (P i j) := (hP.1 i j (by simpa using h)).1
theorem A_rev (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j : Fin 4} (h : i ≠ j) :
    P j i = (P i j).reverse := (hP.1 i j (by simpa using h)).2
theorem A_nd (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j : Fin 4} (h : i ≠ j) :
    (P i j).Nodup := (A_ip hP h).2.1
theorem A_ne (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j : Fin 4} (h : i ≠ j) :
    P i j ≠ [] := (A_ip hP h).1
theorem pair_ne {i j k l : Fin 4} (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l)) :
    s(i, j) ≠ s(k, l) := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne rfl
  · exact absurd (hij.trans hkl) (lt_irrefl _)
theorem A_disj (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j k l : Fin 4} (hij : i < j)
    (hkl : k < l) (hne : (i, j) ≠ (k, l)) {y : V} (hy : y ∈ P i j) : y ∉ P k l :=
  hP.2.1 i j k l (by simpa using hij.ne) (by simpa using hkl.ne) (pair_ne hij hkl hne) y hy
theorem mem_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : y ∈ l :=
  List.mem_of_getElem? h
theorem node_cross (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j k l : Fin 4}
    (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l)) {u u' : ℕ}
    (h : node P i j u = node P k l u') : ∃ r, node P i j u = Sum.inl r := by
  rcases hx : node P i j u with r | y
  · exact ⟨r, rfl⟩
  · rw [hx] at h
    obtain ⟨-, -, a3⟩ := node_inr P i j u y hx
    obtain ⟨-, -, b3⟩ := node_inr P k l u' y h.symm
    exact absurd (mem_of_get b3) (A_disj hP hij hkl hne (mem_of_get a3))
theorem fin_ne_of_lt {i j : Fin 4} (h : i < j) : i ≠ j := h.ne
theorem share_node (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j k l : Fin 4}
    (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l)) {t t' : ℕ} (ht : t < (P i j).length)
    (ht' : t' < (P k l).length) :
    (∃ x, x ∈ s(node P i j t, node P i j (t + 1)) ∧ x ∈ s(node P k l t', node P k l (t' + 1))) ↔
      ∃ r, endAt P i j t r ∧ endAt P k l t' r := by
  constructor
  · rintro ⟨x, hx1, hx2⟩
    rw [Sym2.mem_iff] at hx1 hx2
    obtain ⟨a, ha, hax⟩ : ∃ a, (a = t ∨ a = t + 1) ∧ node P i j a = x := by
      rcases hx1 with h | h
      · exact ⟨t, Or.inl rfl, h.symm⟩
      · exact ⟨t + 1, Or.inr rfl, h.symm⟩
    obtain ⟨b, hb, hbx⟩ : ∃ b, (b = t' ∨ b = t' + 1) ∧ node P k l b = x := by
      rcases hx2 with h | h
      · exact ⟨t', Or.inl rfl, h.symm⟩
      · exact ⟨t' + 1, Or.inr rfl, h.symm⟩
    obtain ⟨r, hr⟩ := node_cross hP hij hkl hne (hax.trans hbx.symm)
    refine ⟨r, ?_, ?_⟩
    · rcases node_inl P i j r a (by omega) hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by omega, h2⟩
      · right; exact ⟨by omega, h2⟩
    · rcases node_inl P k l r b (by omega) (hbx.trans (hax.symm.trans hr)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by omega, h2⟩
      · right; exact ⟨by omega, h2⟩
  · rintro ⟨r, h1, h2⟩
    refine ⟨Sum.inl r, ?_, ?_⟩
    · rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · subst h1; rw [node_zero, h3]; exact Sym2.mem_mk_left _ _
      · rw [h1, node_last P i j (A_ne hP hij.ne), h3]; exact Sym2.mem_mk_right _ _
    · rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · subst h2; rw [node_zero, h3]; exact Sym2.mem_mk_left _ _
      · rw [h2, node_last P k l (A_ne hP hkl.ne), h3]; exact Sym2.mem_mk_right _ _
theorem lt_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : t < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
theorem headL (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j r : Fin 4} (hij : i < j)
    (hr : r = i ∨ r = j) {t : ℕ} {y : V} (hy : (P i j)[t]? = some y) :
    r ≠ oth i j r ∧ y ∈ P r (oth i j r) ∧
      ((P r (oth i j r)).head? = some y ↔ endAt P i j t r) := by
  have hnd := A_nd hP hij.ne
  have ht := lt_of_get hy
  rcases hr with rfl | rfl
  · have ho : oth r j r = j := by simp [oth]
    rw [ho]
    refine ⟨hij.ne, mem_of_get hy, ?_⟩
    rw [List.head?_eq_getElem?]
    unfold endAt
    constructor
    · intro h
      exact Or.inl ⟨(nd_idx hnd hy h), rfl⟩
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · subst h1; exact hy
      · exact absurd h2 hij.ne
  · have ho : oth i r r = i := by simp [oth, hij.ne']
    rw [ho, A_rev hP hij.ne]
    refine ⟨hij.ne', List.mem_reverse.2 (mem_of_get hy), ?_⟩
    rw [List.head?_reverse, List.getLast?_eq_getElem?]
    unfold endAt
    constructor
    · intro h
      have := nd_idx hnd h hy
      exact Or.inr ⟨by omega, rfl⟩
    · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · exact absurd h2.symm hij.ne
      · rw [show (P i r).length - 1 = t by omega]; exact hy
theorem endAt_mem {i j r : Fin 4} {t : ℕ} (h : endAt P i j t r) : r = i ∨ r = j := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h
theorem oth_ne {i j k l r : Fin 4} (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l))
    (hr1 : r = i ∨ r = j) (hr2 : r = k ∨ r = l) : oth i j r ≠ oth k l r := by
  unfold oth
  rw [Ne, Prod.ext_iff] at hne
  rw [Fin.lt_def] at hij hkl
  simp only [Fin.ext_iff] at *
  split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> omega
theorem common_unique {i j k l r r' : Fin 4} (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l))
    (hr1 : r = i ∨ r = j) (hr2 : r = k ∨ r = l) (hr1' : r' = i ∨ r' = j)
    (hr2' : r' = k ∨ r' = l) : r' = r := by
  rw [Ne, Prod.ext_iff] at hne
  rw [Fin.lt_def] at hij hkl
  simp only [Fin.ext_iff] at *
  omega
theorem adj_iff (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j k l : Fin 4} (hij : i < j)
    (hkl : k < l) {t t' : ℕ} {y z : V} (hy : (P i j)[t]? = some y) (hz : (P k l)[t']? = some z) :
    G.Adj y z ↔ ((i, j, t) ≠ (k, l, t') ∧
      ∃ x, x ∈ s(node P i j t, node P i j (t + 1)) ∧ x ∈ s(node P k l t', node P k l (t' + 1))) := by
  have ht := lt_of_get hy
  have ht' := lt_of_get hz
  by_cases hpair : (i, j) = (k, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rw [ip_adj (A_ip hP hij.ne) hy hz]
    have hnd := A_nd hP hij.ne
    have hne := A_ne hP hij.ne
    have key : (∃ x, x ∈ s(node P i j t, node P i j (t + 1)) ∧
        x ∈ s(node P i j t', node P i j (t' + 1))) ↔ (t = t' ∨ t + 1 = t' ∨ t = t' + 1) := by
      constructor
      · rintro ⟨x, hx1, hx2⟩
        rw [Sym2.mem_iff] at hx1 hx2
        have hi := node_inj P i j hij.ne hnd hne
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · have := hi _ _ (by omega) (by omega) h; omega
        · have := hi _ _ (by omega) (by omega) h; omega
        · have := hi _ _ (by omega) (by omega) h; omega
        · have := hi _ _ (by omega) (by omega) h; omega
      · rintro (h | h | h)
        · subst h; exact ⟨_, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        · subst h; exact ⟨_, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
        · subst h; exact ⟨_, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
    rw [key]
    have h3 : (i, j, t) ≠ (i, j, t') ↔ t ≠ t' := by simp
    rw [h3]
    constructor
    · intro h; exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩; omega
  · rw [share_node hP hij hkl hpair ht ht']
    have h3 : (i, j, t) ≠ (k, l, t') := fun h => hpair (by simp_all)
    simp only [ne_eq, h3, not_false_eq_true, true_and]
    by_cases hc : ∃ r, (r = i ∨ r = j) ∧ (r = k ∨ r = l)
    · obtain ⟨r, hr1, hr2⟩ := hc
      obtain ⟨hv1, hyv, hhy⟩ := headL hP hij hr1 hy
      obtain ⟨hw1, hzw, hhz⟩ := headL hP hkl hr2 hz
      have hvw := oth_ne hij hkl hpair hr1 hr2
      rw [hP.2.2.2.1 r (oth i j r) (oth k l r) (by simpa using hv1) (by simpa using hw1) hvw y hyv
        z hzw, hhy, hhz]
      constructor
      · intro h; exact ⟨r, h⟩
      · rintro ⟨r', h1, h2⟩
        have := common_unique hij hkl hpair hr1 hr2 (endAt_mem h1) (endAt_mem h2)
        subst this
        exact ⟨h1, h2⟩
    · push Not at hc
      have hn : ¬ G.Adj y z := by
        have hik : i ≠ k := (hc i (Or.inl rfl)).1
        have hil : i ≠ l := (hc i (Or.inl rfl)).2
        have hjk : j ≠ k := (hc j (Or.inr rfl)).1
        have hjl : j ≠ l := (hc j (Or.inr rfl)).2
        exact hP.2.2.1 i j k l (by simpa using hij.ne) (by simpa using hkl.ne) hik hil hjk hjl y
          (mem_of_get hy) z (mem_of_get hz)
      simp only [hn, false_iff]
      rintro ⟨r, h1, h2⟩
      rcases endAt_mem h2 with h | h
      · exact (hc r (endAt_mem h1)).1 h
      · exact (hc r (endAt_mem h1)).2 h
theorem y_unique (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j k l : Fin 4} (hij : i < j)
    (hkl : k < l) {t t' : ℕ} {y : V} (hy : (P i j)[t]? = some y) (hz : (P k l)[t']? = some y) :
    (i, j, t) = (k, l, t') := by
  by_cases hpair : (i, j) = (k, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rw [nd_idx (A_nd hP hij.ne) hy hz]
  · exact absurd (mem_of_get hz) (A_disj hP hij hkl hpair (mem_of_get hy))
theorem edge_unique (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j k l : Fin 4}
    (hij : i < j) (hkl : k < l) {t t' : ℕ} (ht : t < (P i j).length) (ht' : t' < (P k l).length)
    (h : s(node P i j t, node P i j (t + 1)) = s(node P k l t', node P k l (t' + 1))) :
    (i, j, t) = (k, l, t') := by
  by_cases hpair : (i, j) = (k, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hi := node_inj P i j hij.ne (A_nd hP hij.ne) (A_ne hP hij.ne)
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rw [hi _ _ (by omega) (by omega) h1]
    · have := hi _ _ (by omega) (by omega) h1
      have := hi _ _ (by omega) (by omega) h2
      omega
  · exfalso
    have m1 : node P i j t ∈ s(node P k l t', node P k l (t' + 1)) := h ▸ Sym2.mem_mk_left _ _
    have m2 : node P i j (t + 1) ∈ s(node P k l t', node P k l (t' + 1)) :=
      h ▸ Sym2.mem_mk_right _ _
    have m3 : node P k l t' ∈ s(node P i j t, node P i j (t + 1)) := h.symm ▸ Sym2.mem_mk_left _ _
    have m4 : node P k l (t' + 1) ∈ s(node P i j t, node P i j (t + 1)) :=
      h.symm ▸ Sym2.mem_mk_right _ _
    have hp2 : (k, l) ≠ (i, j) := fun e => hpair e.symm
    have inl_of : ∀ (a b c d : Fin 4) (hab : a < b) (hcd : c < d) (hne : (a, b) ≠ (c, d)) (u u' : ℕ),
        node P a b u ∈ s(node P c d u', node P c d (u' + 1)) → ∃ r, node P a b u = Sum.inl r := by
      intro a b c d hab hcd hne u u' hm
      rw [Sym2.mem_iff] at hm
      rcases hm with hm | hm
      · exact node_cross hP hab hcd hne hm
      · exact node_cross hP hab hcd hne hm
    obtain ⟨r1, e1⟩ := inl_of i j k l hij hkl hpair t t' m1
    obtain ⟨r2, e2⟩ := inl_of i j k l hij hkl hpair (t + 1) t' m2
    obtain ⟨r3, e3⟩ := inl_of k l i j hkl hij hp2 t' t m3
    obtain ⟨r4, e4⟩ := inl_of k l i j hkl hij hp2 (t' + 1) t m4
    have f1 := node_inl P i j r1 t (by omega) e1
    have f2 := node_inl P i j r2 (t + 1) (by omega) e2
    have f3 := node_inl P k l r3 t' (by omega) e3
    have f4 := node_inl P k l r4 (t' + 1) (by omega) e4
    have g1 : r1 = i := by rcases f1 with ⟨-, h⟩ | ⟨h, -⟩ <;> [exact h; omega]
    have g2 : r2 = j := by rcases f2 with ⟨h, -⟩ | ⟨-, h⟩ <;> [omega; exact h]
    have g3 : r3 = k := by rcases f3 with ⟨-, h⟩ | ⟨h, -⟩ <;> [exact h; omega]
    have g4 : r4 = l := by rcases f4 with ⟨h, -⟩ | ⟨-, h⟩ <;> [omega; exact h]
    rw [e1, e2, e3, e4, g1, g2, g3, g4, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hpair (by rw [Sum.inl.inj h1, Sum.inl.inj h2])
    · rw [Sum.inl.inj h1, Sum.inl.inj h2] at hij
      exact absurd (hij.trans hkl) (lt_irrefl _)
end App
def Hg (P : Fin 4 → Fin 4 → List V) : SimpleGraph (Fin 4 ⊕ V) :=
  SimpleGraph.fromRel (fun x y => ∃ i j : Fin 4, i < j ∧ ∃ t, t < (P i j).length ∧
    node P i j t = x ∧ node P i j (t + 1) = y)
section App2
variable {G : SimpleGraph V} {P : Fin 4 → Fin 4 → List V}
theorem node_succ_ne (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j : Fin 4} (hij : i < j)
    {t : ℕ} (ht : t < (P i j).length) : node P i j t ≠ node P i j (t + 1) := by
  intro h
  have := node_inj P i j hij.ne (A_nd hP hij.ne) (A_ne hP hij.ne) _ _ (by omega) (by omega) h
  omega
theorem Hg_adj_node (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {i j : Fin 4} (hij : i < j)
    {t : ℕ} (ht : t < (P i j).length) : (Hg P).Adj (node P i j t) (node P i j (t + 1)) := by
  rw [Hg, SimpleGraph.fromRel_adj]
  exact ⟨node_succ_ne hP hij ht, Or.inl ⟨i, j, hij, t, ht, rfl, rfl⟩⟩
theorem Hg_adj (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) (u v : Fin 4 ⊕ V) :
    (Hg P).Adj u v ↔ ∃ i j, i < j ∧ ∃ t, t + 1 < (trk P i j).length ∧
      (((trk P i j)[t]? = some u ∧ (trk P i j)[t + 1]? = some v) ∨
       ((trk P i j)[t]? = some v ∧ (trk P i j)[t + 1]? = some u)) := by
  simp only [trk_length, trk_get]
  constructor
  · intro h
    rw [Hg, SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨i, j, hij, t, ht, h1, h2⟩ | ⟨i, j, hij, t, ht, h1, h2⟩
    · exact ⟨i, j, hij, t, by omega, Or.inl ⟨⟨by omega, h1⟩, ⟨by omega, h2⟩⟩⟩
    · exact ⟨i, j, hij, t, by omega, Or.inr ⟨⟨by omega, h1⟩, ⟨by omega, h2⟩⟩⟩
  · rintro ⟨i, j, hij, t, ht, ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ | ⟨⟨-, h1⟩, ⟨-, h2⟩⟩⟩
    · rw [← h1, ← h2]; exact Hg_adj_node hP hij (by omega)
    · rw [← h1, ← h2]; exact (Hg_adj_node hP hij (by omega)).symm
theorem Hg_inl (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) {a b : Fin 4}
    (h : (Hg P).Adj (Sum.inl a) (Sum.inl b)) : (P a b).length = 1 := by
  rw [Hg, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨i, j, hij, t, ht, h1, h2⟩ | ⟨i, j, hij, t, ht, h1, h2⟩
  · have f1 := node_inl P i j a t (by omega) h1
    have f2 := node_inl P i j b (t + 1) (by omega) h2
    rcases f1 with ⟨e1, rfl⟩ | ⟨e1, -⟩
    · rcases f2 with ⟨e2, -⟩ | ⟨e2, rfl⟩
      · omega
      · omega
    · omega
  · have f1 := node_inl P i j b t (by omega) h1
    have f2 := node_inl P i j a (t + 1) (by omega) h2
    rcases f1 with ⟨e1, rfl⟩ | ⟨e1, -⟩
    · rcases f2 with ⟨e2, -⟩ | ⟨e2, rfl⟩
      · omega
      · rw [A_rev hP hij.ne, List.length_reverse]; omega
    · omega
theorem Hg_nondeg (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P)
    (hnd : ¬ IsDegenerateApp (⊤ : SimpleGraph (Fin 4)) P) :
    ¬ IsDegenerateK4 (Hg P) Sum.inl := by
  rintro ⟨σ, hσ⟩
  apply hnd
  left
  have h0 := Hg_inl hP (hσ 0)
  have h1 := Hg_inl hP (hσ 1)
  have h2 := Hg_inl hP (hσ 2)
  have h3 := Hg_inl hP (hσ 3)
  have e0 : (0 : Fin 4) + 1 = 1 := by decide
  have e1 : (1 : Fin 4) + 1 = 2 := by decide
  have e2 : (2 : Fin 4) + 1 = 3 := by decide
  have e3 : (3 : Fin 4) + 1 = 0 := by decide
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  refine ⟨⟨SimpleGraph.Iso.refl⟩, σ 0, σ 1, σ 2, σ 3, σ.injective.ne (by decide),
    σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide),
    σ.injective.ne (by decide), σ.injective.ne (by decide), h0, h1, h2, h3⟩
theorem Hg_bip (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) : (Hg P).IsBipartite := by
  classical
  obtain ⟨col, hcol⟩ := hP.2.2.2.2
  let c : Fin 4 ⊕ V → ZMod 2 := Sum.elim col (fun y =>
    if h : ∃ τ : Fin 4 × Fin 4 × ℕ, τ.1 < τ.2.1 ∧ (P τ.1 τ.2.1)[τ.2.2]? = some y then
      col (Classical.choose h).1 + (((Classical.choose h).2.2 + 1 : ℕ) : ZMod 2) else 0)
  have hc : ∀ i j : Fin 4, i < j → ∀ u, u ≤ (P i j).length →
      c (node P i j u) = col i + (u : ZMod 2) := by
    intro i j hij u hu
    by_cases hu0 : u = 0
    · subst hu0; rw [node_zero]; simp [c]
    by_cases hum : u = (P i j).length
    · subst hum
      rw [node_last P i j (A_ne hP hij.ne)]
      simp only [c, Sum.elim_inl]
      have := hcol i j (by simpa using hij.ne)
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination this - col i * h2
    · rw [node_mid P i j u (by omega) (by omega)]
      simp only [c, Sum.elim_inr]
      have hex : ∃ τ : Fin 4 × Fin 4 × ℕ, τ.1 < τ.2.1 ∧
          (P τ.1 τ.2.1)[τ.2.2]? = some ((P i j)[u - 1]'(by omega)) :=
        ⟨(i, j, u - 1), hij, List.getElem?_eq_getElem _⟩
      rw [dif_pos hex]
      have hs := Classical.choose_spec hex
      have := y_unique hP hs.1 hij hs.2 (List.getElem?_eq_getElem (by omega))
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2.2, show u - 1 + 1 = u by omega]
  have valid : ∀ {x y : Fin 4 ⊕ V}, (Hg P).Adj x y → c x ≠ c y := by
    intro x y h
    rw [Hg, SimpleGraph.fromRel_adj] at h
    have key : ∀ i j : Fin 4, i < j → ∀ t, t < (P i j).length →
        c (node P i j t) ≠ c (node P i j (t + 1)) := by
      intro i j hij t ht
      rw [hc i j hij t (by omega), hc i j hij (t + 1) (by omega)]
      push_cast
      intro h
      have : (1 : ZMod 2) = 0 := by linear_combination -h
      exact absurd this (by decide)
    rcases h.2 with ⟨i, j, hij, t, ht, rfl, rfl⟩ | ⟨i, j, hij, t, ht, rfl, rfl⟩
    · exact key i j hij t ht
    · exact (key i j hij t ht).symm
  have := (SimpleGraph.Coloring.mk c valid).colorable
  simpa using this
theorem Hg_edge (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) (e : (Hg P).edgeSet) :
    ∃ y : V, ∃ i j : Fin 4, i < j ∧ ∃ t, (P i j)[t]? = some y ∧
      (e : Sym2 (Fin 4 ⊕ V)) = s(node P i j t, node P i j (t + 1)) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeSet, Hg, SimpleGraph.fromRel_adj] at he
    rcases he.2 with ⟨i, j, hij, t, ht, rfl, rfl⟩ | ⟨i, j, hij, t, ht, rfl, rfl⟩
    · exact ⟨(P i j)[t], i, j, hij, t, List.getElem?_eq_getElem _, rfl⟩
    · exact ⟨(P i j)[t], i, j, hij, t, List.getElem?_eq_getElem _, Sym2.eq_swap⟩
theorem Hg_emb (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) :
    Nonempty ((Hg P).lineGraph ↪g G) := by
  classical
  let f : (Hg P).edgeSet → V := fun e => Classical.choose (Hg_edge hP e)
  have hf : ∀ e, ∃ i j : Fin 4, i < j ∧ ∃ t, (P i j)[t]? = some (f e) ∧
      (e : Sym2 (Fin 4 ⊕ V)) = s(node P i j t, node P i j (t + 1)) :=
    fun e => Classical.choose_spec (Hg_edge hP e)
  have hinj : Function.Injective f := by
    intro e1 e2 h
    obtain ⟨i, j, hij, t, h1, h1e⟩ := hf e1
    obtain ⟨k, l, hkl, t', h2, h2e⟩ := hf e2
    rw [h] at h1
    have := y_unique hP hij hkl h1 h2
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact Subtype.ext (h1e.trans h2e.symm)
  refine ⟨⟨⟨f, hinj⟩, ?_⟩⟩
  intro e1 e2
  simp only [Function.Embedding.coeFn_mk]
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  obtain ⟨i, j, hij, t, h1, h1e⟩ := hf e1
  obtain ⟨k, l, hkl, t', h2, h2e⟩ := hf e2
  rw [adj_iff hP hij hkl h1 h2, h1e, h2e]
  have hne : (i, j, t) ≠ (k, l, t') ↔ e1 ≠ e2 := by
    constructor
    · intro h he
      apply h
      rw [he] at h1e
      exact edge_unique hP hij hkl (lt_of_get h1) (lt_of_get h2) (h1e.symm.trans h2e)
    · intro h he
      apply h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact Subtype.ext (h1e.trans h2e.symm)
  rw [hne]
end App2
theorem transport {W V : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (H₀ : SimpleGraph W) (br : Fin 4 → W) (L : Fin 4 → Fin 4 → List W)
    (h1 : Function.Injective br)
    (h2 : ∀ i j, i < j → 2 ≤ (L i j).length ∧ (L i j).Nodup ∧
      (L i j).head? = some (br i) ∧ (L i j).getLast? = some (br j))
    (h4 : ∀ i j, i < j → ∀ k, br k ∈ L i j → k = i ∨ k = j)
    (h5 : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → ∀ w, w ∈ L i j → w ∈ L k l →
      ∃ m, w = br m)
    (h6 : ∀ u v, H₀.Adj u v ↔ ∃ i j, i < j ∧ ∃ t, t + 1 < (L i j).length ∧
      (((L i j)[t]? = some u ∧ (L i j)[t + 1]? = some v) ∨
       ((L i j)[t]? = some v ∧ (L i j)[t + 1]? = some u)))
    (hbip : H₀.IsBipartite) (hemb : Nonempty (H₀.lineGraph ↪g G)) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (br' : Fin 4 → Fin n) (R : Fin 4 → Fin 4 → List (Fin n)),
      IsK4Subdivision H br' R ∧ H.IsBipartite ∧ (IsDegenerateK4 H br' → IsDegenerateK4 H₀ br) ∧
        Nonempty (H.lineGraph ↪g G) := by
  classical
  let S : Finset W := Finset.univ.filter (fun w => ∃ i j : Fin 4, i < j ∧ w ∈ L i j)
  have hS : ∀ w, w ∈ S ↔ ∃ i j : Fin 4, i < j ∧ w ∈ L i j := by
    intro w; simp [S]
  have hbrS : ∀ k, br k ∈ S := by
    intro k
    rw [hS]
    have h01 := h2 0 1 (by decide)
    have h12 := h2 1 2 (by decide)
    have h23 := h2 2 3 (by decide)
    have hh : ∀ (l : List W) (x : W), l.head? = some x → x ∈ l := fun l x h =>
      List.mem_of_mem_head? h
    have hl : ∀ (l : List W) (x : W), l.getLast? = some x → x ∈ l := fun l x h =>
      List.mem_of_getLast? h
    fin_cases k
    · exact ⟨0, 1, by decide, hh _ _ h01.2.2.1⟩
    · exact ⟨0, 1, by decide, hl _ _ h01.2.2.2⟩
    · exact ⟨1, 2, by decide, hl _ _ h12.2.2.2⟩
    · exact ⟨2, 3, by decide, hl _ _ h23.2.2.2⟩
  let n := S.card
  let e : S ≃ Fin n := S.equivFin
  let ρ : Fin n → W := fun k => (e.symm k).1
  have hρinj : Function.Injective ρ := by
    intro a b hab
    have : e.symm a = e.symm b := Subtype.ext hab
    simpa using this
  have hρS : ∀ k, ρ k ∈ S := fun k => (e.symm k).2
  let g : W → Fin n := fun w => if h : w ∈ S then e ⟨w, h⟩ else e ⟨br 0, hbrS 0⟩
  have hgρ : ∀ k, g (ρ k) = k := by
    intro k
    simp only [g, dif_pos (hρS k)]
    simp [ρ]
  have hρg : ∀ w, w ∈ S → ρ (g w) = w := by
    intro w hw
    simp only [g, dif_pos hw]
    simp [ρ]
  have hginj : ∀ a b, a ∈ S → b ∈ S → g a = g b → a = b := by
    intro a b ha hb hab
    rw [← hρg a ha, ← hρg b hb, hab]
  have hLS : ∀ i j, i < j → ∀ w ∈ L i j, w ∈ S := fun i j hij w hw => (hS w).2 ⟨i, j, hij, hw⟩
  let ρe : Fin n ↪ W := ⟨ρ, hρinj⟩
  let H : SimpleGraph (Fin n) := H₀.comap ρ
  let R : Fin 4 → Fin 4 → List (Fin n) := fun i j => (L i j).map g
  let br' : Fin 4 → Fin n := fun k => g (br k)
  have hR : ∀ i j, i < j → ∀ (t : ℕ) (u : Fin n), (R i j)[t]? = some u ↔ (L i j)[t]? = some (ρ u) := by
    intro i j hij t u
    simp only [R, List.getElem?_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hρg w (hLS i j hij w (List.mem_of_getElem? hw))]
      exact hw
    · intro hw
      exact ⟨ρ u, hw, hgρ u⟩
  refine ⟨n, H, br', R, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b hab
    exact h1 (hginj _ _ (hbrS a) (hbrS b) hab)
  · intro i j hij
    obtain ⟨hl, hnd, hh, hlast⟩ := h2 i j hij
    refine ⟨by simpa [R] using hl, ?_, ?_, ?_⟩
    · exact List.Nodup.map_on (fun x hx y hy hxy => hginj x y (hLS i j hij x hx) (hLS i j hij y hy) hxy) hnd
    · simp [R, List.head?_map, hh, br']
    · simp [R, List.getLast?_map, hlast, br']
  · intro k
    obtain ⟨i, j, hij, hk⟩ := (hS (ρ k)).1 (hρS k)
    refine ⟨i, j, hij, ?_⟩
    simp only [R, List.mem_map]
    exact ⟨ρ k, hk, hgρ k⟩
  · intro i j hij k hk
    simp only [R, List.mem_map, br'] at hk
    obtain ⟨w, hw, hwk⟩ := hk
    have := hginj w (br k) (hLS i j hij w hw) (hbrS k) hwk
    subst this
    exact h4 i j hij k hw
  · intro i j k l hij hkl hne w hw1 hw2
    simp only [R, List.mem_map] at hw1 hw2
    obtain ⟨x, hx, rfl⟩ := hw1
    obtain ⟨y, hy, hxy⟩ := hw2
    have := hginj y x (hLS k l hkl y hy) (hLS i j hij x hx) hxy
    subst this
    obtain ⟨m, hm⟩ := h5 i j k l hij hkl hne y hx hy
    exact ⟨m, by simp [br', hm]⟩
  · intro u v
    show H₀.Adj (ρ u) (ρ v) ↔ _
    rw [h6]
    constructor
    · rintro ⟨i, j, hij, t, ht, hh⟩
      refine ⟨i, j, hij, t, by simpa [R] using ht, ?_⟩
      rw [hR i j hij, hR i j hij, hR i j hij, hR i j hij]
      exact hh
    · rintro ⟨i, j, hij, t, ht, hh⟩
      refine ⟨i, j, hij, t, by simpa [R] using ht, ?_⟩
      rw [hR i j hij, hR i j hij, hR i j hij, hR i j hij] at hh
      exact hh
  · exact hbip.of_hom (SimpleGraph.Hom.comap ρ H₀)
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun k => ?_⟩
    have := hσ k
    change H₀.Adj (ρ (g (br (σ k)))) (ρ (g (br (σ (k + 1))))) at this
    rwa [hρg _ (hbrS _), hρg _ (hbrS _)] at this
  · obtain ⟨φ⟩ := hemb
    exact ⟨((SimpleGraph.Embedding.comap ρe H₀).toCopy.toLineGraphEmbedding).trans φ⟩
theorem appears_of_appearance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Fin 4 → Fin 4 → List V) (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) :
    AppearsK4 G ∧ (¬ IsDegenerateApp (⊤ : SimpleGraph (Fin 4)) P → AppearsK4Nondegenerate G) := by
  classical
  have h2 : ∀ i j : Fin 4, i < j → 2 ≤ (trk P i j).length ∧ (trk P i j).Nodup ∧
      (trk P i j).head? = some (Sum.inl i) ∧ (trk P i j).getLast? = some (Sum.inl j) := by
    intro i j hij
    have hne := A_ne hP hij.ne
    have hlen : 1 ≤ (P i j).length := by
      rcases h : P i j with _ | ⟨a, l⟩
      · exact absurd h hne
      · simp
    refine ⟨by rw [trk_length]; omega, ?_, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      exact node_inj P i j hij.ne (A_nd hP hij.ne) hne x y (by omega) (by omega) hxy
    · rw [List.head?_eq_getElem?, trk_get]
      exact ⟨by omega, node_zero P i j⟩
    · rw [List.getLast?_eq_getElem?, trk_length, trk_get]
      refine ⟨by omega, ?_⟩
      rw [show (P i j).length + 1 - 1 = (P i j).length by omega]
      exact node_last P i j hne
  have h4 : ∀ i j : Fin 4, i < j → ∀ k, (Sum.inl k : Fin 4 ⊕ V) ∈ trk P i j → k = i ∨ k = j := by
    intro i j hij k hk
    obtain ⟨u, hu, hk⟩ := (mem_trk P i j _).1 hk
    rcases node_inl P i j k u hu hk with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have h5 : ∀ i j k l : Fin 4, i < j → k < l → (i, j) ≠ (k, l) → ∀ w, w ∈ trk P i j →
      w ∈ trk P k l → ∃ m, w = Sum.inl m := by
    intro i j k l hij hkl hne w hw1 hw2
    obtain ⟨u, -, rfl⟩ := (mem_trk P i j _).1 hw1
    obtain ⟨u', -, hu'⟩ := (mem_trk P k l _).1 hw2
    exact node_cross hP hij hkl hne hu'.symm
  obtain ⟨n, H, br', R, hsub, hbip, hdeg, hemb⟩ := transport G (Hg P) Sum.inl (trk P)
    Sum.inl_injective h2 h4 h5 (Hg_adj hP) (Hg_bip hP) (Hg_emb hP)
  refine ⟨⟨n, H, br', R, hsub, hbip, hemb⟩, fun hnd => ⟨n, H, br', R, hsub, hbip, ?_, hemb⟩⟩
  exact fun hd => Hg_nondeg hP hnd (hdeg hd)
end SPGT.S10B
open SPGT StrongPerfectGraph.Main
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Fin 4 → Fin 4 → List V) (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) :
    AppearsK4 G ∧ (¬ IsDegenerateApp (⊤ : SimpleGraph (Fin 4)) P → AppearsK4Nondegenerate G) :=
  SPGT.S10B.appears_of_appearance G P hP
