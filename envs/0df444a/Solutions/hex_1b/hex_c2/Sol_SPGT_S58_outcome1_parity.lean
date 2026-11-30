-- Prove2me | solution 1 for SPGT.S58.outcome1_parity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:50:02.941898+00:00
-- url     : https://prove2.me/submissions/d6c46ae9-f19a-4e48-ac8f-cd00de3b5abe

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Theorems.hex_0f.hex_36.Thm_SPGT_S58_rung_track_path
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58m
section basic
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem idx_inj {l : List V} (hnd : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : l[i] = l[j]) : i = j := (hnd.getElem_inj_iff).mp h
theorem last_idx {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length)
    (h : l.getLast? = some l[i]) : i + 1 = l.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  have := idx_inj hnd (by omega) hi (Option.some_inj.mp h)
  omega
theorem head_idx {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length)
    (h : l.head? = some l[i]) : i = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  exact (idx_inj hnd (by omega) hi (Option.some_inj.mp h)).symm
theorem same_edge (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d)
    {z : V} (h1 : z ∈ R a b) (h2 : z ∈ R c d) : s(a, b) = s(c, d) := by
  by_contra h
  exact hR.2.1 a b c d hab hcd h z h1 h2
theorem appN_end (hR : IsAppearance J G R) {a b t : W} (hab : J.Adj a b) {z : V}
    (hz : z ∈ R a b) (ht : z ∈ appN J R t) :
    (t = a ∧ (R a b).head? = some z) ∨ (t = b ∧ (R a b).getLast? = some z) := by
  obtain ⟨e, hte, he⟩ := ht
  have hze : z ∈ R t e := List.mem_of_head? he
  rcases Sym2.eq_iff.mp (same_edge hR hte hab hze hz) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, he⟩
  · right
    refine ⟨rfl, ?_⟩
    rw [(hR.1 e t hab).2, List.head?_reverse] at he
    exact he
theorem adj_shared (hR : IsAppearance J G R) {t e f : W} (hte : J.Adj t e) (htf : J.Adj t f)
    (hef : e ≠ f) {z w : V} (hz : z ∈ R t e) (hw : w ∈ R t f) :
    G.Adj z w ↔ ∃ s, z ∈ appN J R s ∧ w ∈ appN J R s := by
  rw [hR.2.2.2.1 t e f hte htf hef z hz w hw]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨t, ⟨e, hte, h1⟩, ⟨f, htf, h2⟩⟩
  · rintro ⟨s, hs1, hs2⟩
    rcases appN_end hR hte hz hs1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · rcases appN_end hR htf hw hs2 with ⟨-, h2⟩ | ⟨h, -⟩
      · exact ⟨h1, h2⟩
      · exact absurd h htf.ne
    · rcases appN_end hR htf hw hs2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h.symm hte.ne
      · exact absurd h hef
theorem mem_rev (hR : IsAppearance J G R) {a b : W} (hab : J.Adj a b) {z : V} :
    z ∈ R b a ↔ z ∈ R a b := by
  rw [(hR.1 a b hab).2, List.mem_reverse]
theorem F1 (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d)
    (hne : s(a, b) ≠ s(c, d)) {z w : V} (hz : z ∈ R a b) (hw : w ∈ R c d) :
    G.Adj z w ↔ ∃ s, z ∈ appN J R s ∧ w ∈ appN J R s := by
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := by rintro rfl; exact hne rfl
    exact adj_shared hR hab hcd hbd hz hw
  by_cases had : a = d
  · subst had
    have hbc : b ≠ c := by rintro rfl; exact hne Sym2.eq_swap
    exact adj_shared hR hab hcd.symm hbc hz ((mem_rev hR hcd).mpr hw)
  by_cases hbc : b = c
  · subst hbc
    have had' : a ≠ d := had
    exact adj_shared hR hab.symm hcd had' ((mem_rev hR hab).mpr hz) hw
  by_cases hbd : b = d
  · subst hbd
    exact adj_shared hR hab.symm hcd.symm hac ((mem_rev hR hab).mpr hz) ((mem_rev hR hcd).mpr hw)
  constructor
  · intro h
    exact absurd h (hR.2.2.1 a b c d hab hcd hac had hbc hbd z hz w hw)
  · rintro ⟨s, hs1, hs2⟩
    exfalso
    rcases appN_end hR hab hz hs1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases appN_end hR hcd hw hs2 with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hac h, had h, hbc h, hbd h]
theorem take_appN (hR : IsAppearance J G R) {x y t : W} (hxy : J.Adj x y) {n : ℕ}
    (hn : n < (R x y).length) {z : V} (hz : z ∈ (R x y).take n) :
    z ∈ appN J R t ↔ t = x ∧ (R x y).head? = some z := by
  constructor
  · intro ht
    rcases appN_end hR hxy (List.mem_of_mem_take hz) ht with h | ⟨-, hl⟩
    · exact h
    · exfalso
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      rw [List.getElem_take] at hl
      have hi' : i < n := by simp at hi; omega
      have := last_idx (hR.1 x y hxy).1.2.1 (by omega) hl
      omega
  · rintro ⟨rfl, h⟩
    exact ⟨y, hxy, h⟩
theorem nd (hR : IsAppearance J G R) {a b : W} (hab : J.Adj a b) : (R a b).Nodup :=
  (hR.1 a b hab).1.2.1
theorem ne_nil (hR : IsAppearance J G R) {a b : W} (hab : J.Adj a b) : R a b ≠ [] :=
  (hR.1 a b hab).1.1
end basic
end S58m
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58m
def flatT {W V : Type*} (R : W → W → List V) (T : List W) : List V :=
  (T.zip T.tail).flatMap (fun e => R e.1 e.2)
section flat
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
@[simp] theorem flatT_nil : flatT R ([] : List W) = [] := by simp [flatT]
@[simp] theorem flatT_one (a : W) : flatT R [a] = [] := by simp [flatT]
theorem flatT_cons2 (a b : W) (t : List W) : flatT R (a :: b :: t) = R a b ++ flatT R (b :: t) := by
  simp [flatT]
theorem flatT_mem : ∀ (T : List W), T.IsChain J.Adj → ∀ z ∈ flatT R T,
    ∃ a b, a ∈ T ∧ b ∈ T ∧ J.Adj a b ∧ z ∈ R a b
  | [], _, z, hz => by simp at hz
  | [_], _, z, hz => by simp at hz
  | a :: b :: t, h, z, hz => by
    rw [List.isChain_cons_cons] at h
    rw [flatT_cons2, List.mem_append] at hz
    rcases hz with hz | hz
    · exact ⟨a, b, by simp, by simp, h.1, hz⟩
    · obtain ⟨c, d, hc, hd, hcd, hz⟩ := flatT_mem (b :: t) h.2 z hz
      exact ⟨c, d, List.mem_cons_of_mem _ hc, List.mem_cons_of_mem _ hd, hcd, hz⟩
theorem flatT_snoc (x : W) : ∀ (L : List W), L ≠ [] →
    flatT R (L ++ [x]) = flatT R L ++ R (L.getLast?.getD x) x
  | [], h => (h rfl).elim
  | [y], _ => by simp [flatT]
  | y :: z :: t, _ => by
    have ih := flatT_snoc x (z :: t) (by simp)
    rw [List.cons_append, List.cons_append, flatT_cons2, ← List.cons_append, ih, flatT_cons2]
    simp [List.getLast?_cons_cons]
theorem flatT_rev (hR : IsAppearance J G R) : ∀ (T : List W), T.IsChain J.Adj →
    (flatT R T).reverse = flatT R T.reverse
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    have ih := flatT_rev hR (b :: t) h.2
    rw [flatT_cons2, List.reverse_append, ih]
    rw [show (a :: b :: t).reverse = (b :: t).reverse ++ [a] by simp]
    rw [flatT_snoc a _ (by simp)]
    have : (b :: t).reverse.getLast? = some b := by simp
    rw [this, Option.getD_some, (hR.1 a b h.1).2]
theorem flatT_head (hR : IsAppearance J G R) (a b : W) (t : List W) (hab : J.Adj a b) :
    (flatT R (a :: b :: t)).head? = (R a b).head? := by
  rw [flatT_cons2]
  obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil (ne_nil hR hab)
  rw [hx]; simp
theorem flatT_appN_head (hR : IsAppearance J G R) (a b : W) (t : List W)
    (hnd : (a :: b :: t).Nodup) (hch : (a :: b :: t).IsChain J.Adj) {z : V}
    (hz : z ∈ flatT R (a :: b :: t)) :
    z ∈ appN J R a ↔ (flatT R (a :: b :: t)).head? = some z := by
  have hab : J.Adj a b := (List.isChain_cons_cons.mp hch).1
  have ha : a ∉ b :: t := (List.nodup_cons.mp hnd).1
  rw [flatT_head hR a b t hab]
  have hz' := hz
  rw [flatT_cons2, List.mem_append] at hz'
  rcases hz' with hz' | hz'
  · constructor
    · intro h
      rcases appN_end hR hab hz' h with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 hab.ne
    · intro h; exact ⟨b, hab, h⟩
  · obtain ⟨c, d, hc, hd, hcd, hzc⟩ := flatT_mem (b :: t) (List.isChain_cons_cons.mp hch).2 z hz'
    constructor
    · intro h
      exfalso
      rcases appN_end hR hcd hzc h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ha hc
      · exact ha hd
    · intro h
      exfalso
      have := same_edge hR hab hcd (List.mem_of_head? h) hzc
      rcases Sym2.eq_iff.mp this with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ha hc
      · exact ha hd
theorem chain_rev {T : List W} (h : T.IsChain J.Adj) : T.reverse.IsChain J.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ h => h.symm)
theorem flatT_appN_last (hR : IsAppearance J G R) (T : List W) (hnd : T.Nodup)
    (hch : T.IsChain J.Adj) (h2 : 2 ≤ T.length) {x : W} (hx : T.getLast? = some x) {z : V}
    (hz : z ∈ flatT R T) :
    z ∈ appN J R x ↔ (flatT R T).getLast? = some z := by
  have hrev := flatT_rev hR T hch
  rw [← List.head?_reverse, hrev]
  have hz' : z ∈ flatT R T.reverse := by rw [← hrev]; exact List.mem_reverse.mpr hz
  obtain ⟨a, b, t, ht⟩ : ∃ a b t, T.reverse = a :: b :: t := by
    have hl : T.reverse.length = T.length := List.length_reverse
    rcases h : T.reverse with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rw [h] at hl; simp at hl; omega
    · rw [h] at hl; simp at hl; omega
    · exact ⟨a, b, t, rfl⟩
  have hxa : x = a := by
    have : T.reverse.head? = some x := by rw [List.head?_reverse]; exact hx
    rw [ht] at this; simp at this; exact this.symm
  subst hxa
  rw [ht] at hz' ⊢
  have hnd' : (x :: b :: t).Nodup := by rw [← ht]; exact List.nodup_reverse.mpr hnd
  have hch' : (x :: b :: t).IsChain J.Adj := by rw [← ht]; exact chain_rev hch
  exact flatT_appN_head hR x b t hnd' hch' hz'
theorem flatT_len_ge : ∀ (T : List W), T.IsChain J.Adj → (∀ a b, J.Adj a b → R a b ≠ []) →
    T.length ≤ (flatT R T).length + 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: t, h, hne => by
    rw [List.isChain_cons_cons] at h
    have ih := flatT_len_ge (b :: t) h.2 hne
    rw [flatT_cons2, List.length_append]
    have : 0 < (R a b).length := List.length_pos_iff.mpr (hne a b h.1)
    simp only [List.length_cons] at ih ⊢
    omega
theorem flatT_parity (col : W → ZMod 2) (hcol : ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) :
    ∀ (a : W) (t : List W), (a :: t).IsChain J.Adj →
    ((flatT R (a :: t)).length : ZMod 2) = col a + col ((a :: t).getLast (by simp))
  | a, [], _ => by simp; exact (CharTwo.add_self_eq_zero _).symm
  | a, b :: t, h => by
    rw [List.isChain_cons_cons] at h
    have ih := flatT_parity col hcol b t h.2
    rw [flatT_cons2, List.length_append, Nat.cast_add, ih, ← hcol a b h.1, List.getLast_cons_cons]
    have : col b + col b = 0 := CharTwo.add_self_eq_zero _
    linear_combination this
end flat
end S58m
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58m
section ip
variable {V : Type*} {G : SimpleGraph V}
theorem ip_append {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔ (p.getLast? = some x ∧ q.head? = some y)) :
    IsInducedPath G (p ++ q) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  obtain ⟨hne', hnd', hB⟩ := hq
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hne'
  refine ⟨by simp [hne], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, hnd', ?_⟩
    intro x hx z hz
    rintro rfl
    exact hd x hx hz
  · have key : ∀ i (hi : i < p.length) k (hk : k < q.length),
        (G.Adj p[i] q[k] ↔ i + 1 = p.length ∧ k = 0) := by
      intro i hi k hk
      rw [hc _ (List.getElem_mem hi) _ (List.getElem_mem hk)]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨last_idx hnd hi h1, head_idx hnd' hk h2⟩
      · rintro ⟨h1, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          congr 2; omega
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk]
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 p.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 p.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · rw [List.getElem_append_left hil, List.getElem_append_right hjl, key _ hil _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_left hjl, G.adj_comm,
        key _ hjl _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      have := hB ⟨i - p.length, by omega⟩ ⟨j - p.length, by omega⟩
      simp only [List.get_eq_getElem] at this
      rw [this]
      omega
theorem ip_reverse {p : List V} (hp : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hA ⟨p.length - 1 - i, by omega⟩ ⟨p.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega
theorem ip_take {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : 0 < t) : IsInducedPath G (p.take t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · rw [Ne, List.take_eq_nil_iff]
    rintro (h | h)
    · omega
    · exact hne h
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    simp only [List.get_eq_getElem, List.getElem_take]
    exact hA ⟨i, by omega⟩ ⟨j, by omega⟩
def IP0 (G : SimpleGraph V) (l : List V) : Prop := l = [] ∨ IsInducedPath G l
theorem ip0_append {p q : List V} (hp : IP0 G p) (hq : IP0 G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔ (p.getLast? = some x ∧ q.head? = some y)) :
    IP0 G (p ++ q) := by
  rcases hp with rfl | hp
  · simpa using hq
  rcases hq with rfl | hq
  · rw [List.append_nil]; exact Or.inr hp
  exact Or.inr (ip_append hp hq hd hc)
theorem hole_even (hG : IsBerge G) {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔
      (p.getLast? = some x ∧ q.head? = some y) ∨ (p.head? = some x ∧ q.getLast? = some y))
    (h4 : 4 ≤ p.length + q.length) : Even (p.length + q.length) := by
  obtain ⟨d, -⟩ := List.exists_mem_of_ne_nil _ hp.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hq.1
  have h1 := SPGT.RR.IP_of_isInducedPath hp d
  have h2 := SPGT.RR.IP_of_isInducedPath hq d
  have hh := SPGT.RR.hole_of_append h1 h2 (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega)]
      intro he
      have hm : q[j] ∈ q := List.getElem_mem _
      rw [← he] at hm
      exact hd _ (List.getElem_mem _) hm)
    (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega),
        hc _ (List.getElem_mem _) _ (List.getElem_mem _)]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨by have := last_idx hp.2.1 (by omega) h1; omega, head_idx hq.2.1 (by omega) h2⟩
        · right; exact ⟨head_idx hp.2.1 (by omega) h1, by have := last_idx hq.2.1 (by omega) h2; omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left
          refine ⟨?_, ?_⟩
          · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; congr 2; omega
          · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; congr 2; omega
        · right
          refine ⟨?_, ?_⟩
          · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; congr 2; omega
          · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; congr 2; omega)
    (by omega)
  have := hh.even hG.1
  have e : p.length - 1 + (q.length - 1) + 2 = p.length + q.length := by omega
  rw [e] at this
  exact this
end ip
end S58m
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58m
def Dset {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) (x y : W) (n : ℕ) : Set V :=
  if n = 0 then appN J R x else {z | (R x y)[n - 1]? = some z ∨ (R x y)[n]? = some z}
def Exit {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) (T : List W) (x y : W) (n : ℕ) :
    Prop :=
  n = 0 ∨ (0 < n ∧ J.Adj x y ∧ n < (R x y).length ∧ y ∉ T)
section q
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem exit_mem {T : List W} {x y : W} {n : ℕ} (hE : Exit J R T x y n) {z : V}
    (hz : z ∈ (R x y).take n) : 0 < n ∧ J.Adj x y ∧ n < (R x y).length ∧ y ∉ T ∧ z ∈ R x y := by
  rcases hE with rfl | ⟨h0, h1, h2, h3⟩
  · simp at hz
  · exact ⟨h0, h1, h2, h3, List.mem_of_mem_take hz⟩
theorem ne_of_notin {T : List W} {a b x y : W} (ha : a ∈ T) (hb : b ∈ T) (hy : y ∉ T) :
    s(a, b) ≠ s(x, y) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨-, rfl⟩ | ⟨rfl, -⟩
  · exact hy hb
  · exact hy ha
theorem head_take_pos {l : List V} {n : ℕ} (hn : 0 < n) : (l.take n).head? = l.head? := by
  rw [List.head?_take, if_neg (by omega)]
theorem q_props (hR : IsAppearance J G R) {T : List W} (hnd : T.Nodup) (hch : T.IsChain J.Adj)
    {x1 x2 y1 y2 : W} {n1 n2 : ℕ} (hh : T.head? = some x2) (hl : T.getLast? = some x1)
    (hE1 : Exit J R T x1 y1 n1) (hE2 : Exit J R T x2 y2 n2)
    (hdiff : 0 < n1 → 0 < n2 → s(x1, y1) ≠ s(x2, y2)) :
    IP0 G (((R x2 y2).take n2).reverse ++ (flatT R T ++ (R x1 y1).take n1)) ∧
    (∀ z ∈ ((R x2 y2).take n2).reverse ++ (flatT R T ++ (R x1 y1).take n1), z ∈ appVerts J R) ∧
    (∀ z ∈ ((R x2 y2).take n2).reverse ++ (flatT R T ++ (R x1 y1).take n1),
      z ∈ Dset J R x1 y1 n1 ↔
        (((R x2 y2).take n2).reverse ++ (flatT R T ++ (R x1 y1).take n1)).getLast? = some z) := by
  set A2 := (R x2 y2).take n2 with hA2
  set A1 := (R x1 y1).take n1 with hA1
  set M := flatT R T with hM
  have hMmem : ∀ z ∈ M, ∃ a b, a ∈ T ∧ b ∈ T ∧ J.Adj a b ∧ z ∈ R a b := flatT_mem T hch
  have dA1M : ∀ z ∈ A1, z ∉ M := by
    intro z hz hzM
    obtain ⟨-, hxy, -, hy, hzR⟩ := exit_mem hE1 hz
    obtain ⟨a, b, ha, hb, hab, hzab⟩ := hMmem z hzM
    exact ne_of_notin ha hb hy (same_edge hR hab hxy hzab hzR)
  have dA2M : ∀ z ∈ A2, z ∉ M := by
    intro z hz hzM
    obtain ⟨-, hxy, -, hy, hzR⟩ := exit_mem hE2 hz
    obtain ⟨a, b, ha, hb, hab, hzab⟩ := hMmem z hzM
    exact ne_of_notin ha hb hy (same_edge hR hab hxy hzab hzR)
  have dA2A1 : ∀ z ∈ A2, z ∉ A1 := by
    intro z hz hz1
    obtain ⟨h0, hxy, -, -, hzR⟩ := exit_mem hE2 hz
    obtain ⟨h0', hxy', -, -, hzR'⟩ := exit_mem hE1 hz1
    exact hdiff h0' h0 (same_edge hR hxy' hxy hzR' hzR)
  obtain ⟨rest, rfl⟩ : ∃ rest, T = x2 :: rest := by
    rcases T with _ | ⟨a, rest⟩
    · simp at hh
    · simp at hh; exact ⟨rest, by rw [hh]⟩
  have ipA1 : IP0 G A1 := by
    rcases hE1 with h | ⟨h0, hxy, -, -⟩
    · left; rw [hA1, h]; simp
    · exact Or.inr (ip_take (hR.1 x1 y1 hxy).1 h0)
  have ipA2 : IP0 G A2.reverse := by
    rcases hE2 with h | ⟨h0, hxy, -, -⟩
    · left; rw [hA2, h]; simp
    · exact Or.inr (ip_reverse (ip_take (hR.1 x2 y2 hxy).1 h0))
  have hA2last : A2.reverse.getLast? = if n2 = 0 then none else (R x2 y2).head? := by
    rw [List.getLast?_reverse, hA2, List.head?_take]
  rcases rest with _ | ⟨b, t⟩
  · 
    have hx : x1 = x2 := by simp at hl; exact hl.symm
    subst hx
    have hM0 : M = [] := by rw [hM]; simp
    rw [hM0, List.nil_append]
    refine ⟨?_, ?_, ?_⟩
    · refine ip0_append ipA2 ipA1 (fun z hz hz' => dA2A1 z (List.mem_reverse.mp hz) hz') ?_
      intro z hz w hw
      have hz' := List.mem_reverse.mp hz
      obtain ⟨h0, hxy, hn, -, hzR⟩ := exit_mem hE2 hz'
      obtain ⟨h0', hxy', hn', -, hwR⟩ := exit_mem hE1 hw
      rw [F1 hR hxy hxy' (fun e => hdiff h0' h0 e.symm) hzR hwR, hA2last, if_neg (by omega),
        hA1, head_take_pos h0']
      constructor
      · rintro ⟨s, hs1, hs2⟩
        rw [take_appN hR hxy hn hz'] at hs1
        rw [take_appN hR hxy' hn' hw] at hs2
        exact ⟨hs1.2, hs2.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨x1, ⟨y2, hxy, h1⟩, ⟨y1, hxy', h2⟩⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨-, hxy, -, -, hzR⟩ := exit_mem hE2 (List.mem_reverse.mp hz)
        exact ⟨x1, y2, hxy, hzR⟩
      · obtain ⟨-, hxy, -, -, hzR⟩ := exit_mem hE1 hz
        exact ⟨x1, y1, hxy, hzR⟩
    · intro z hz
      rcases hE1 with h1 | ⟨h0, hxy, hn, hy⟩
      · 
        have hA10 : A1 = [] := by rw [hA1, h1]; simp
        rw [hA10, List.append_nil] at hz ⊢
        obtain ⟨h0, hxy, hn, -, hzR⟩ := exit_mem hE2 (List.mem_reverse.mp hz)
        simp only [Dset, if_pos h1]
        rw [take_appN hR hxy hn (List.mem_reverse.mp hz), hA2last, if_neg (by omega)]
        simp
      · have hA1ne : A1 ≠ [] := by
          rw [hA1]; intro h
          rw [List.take_eq_nil_iff] at h
          rcases h with h | h
          · omega
          · exact ne_nil hR hxy h
        rw [List.getLast?_append_of_ne_nil _ hA1ne, hA1, List.getLast?_take, if_neg (by omega),
          List.getElem?_eq_getElem (by omega), Option.some_or]
        simp only [Dset, if_neg (show ¬ n1 = 0 by omega), Set.mem_setOf_eq]
        rw [List.getElem?_eq_getElem (by omega)]
        constructor
        · rintro (h | h)
          · exact h
          · exfalso
            rw [List.getElem?_eq_getElem hn, Option.some_inj] at h
            subst h
            rcases List.mem_append.mp hz with hz | hz
            · obtain ⟨h0', hxy', -, -, hzR⟩ := exit_mem hE2 (List.mem_reverse.mp hz)
              exact hdiff h0 h0' (same_edge hR hxy hxy' (List.getElem_mem _) hzR)
            · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hz
              rw [List.getElem_take] at he
              have hi' : i < n1 := by rw [hA1, List.length_take] at hi; omega
              have := idx_inj (nd hR hxy) (by omega) hn he
              omega
        · intro h; exact Or.inl h
  · 
    have hx2b : J.Adj x2 b := (List.isChain_cons_cons.mp hch).1
    have h2T : 2 ≤ (x2 :: b :: t).length := by simp
    have hMne : M ≠ [] := by
      have := flatT_len_ge (R := R) (x2 :: b :: t) hch (fun a b h => ne_nil hR h)
      rw [← hM] at this
      intro h; rw [h] at this; simp at this
    have hx12 : x1 ≠ x2 := by
      intro e
      subst e
      have h1 : (x1 :: b :: t).getLast? = (b :: t).getLast? := List.getLast?_cons_cons
      rw [h1] at hl
      exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? hl)
    have ipM : IP0 G M := Or.inr (SPGT.S58.rung_track_path J G R hR _ h2T hnd hch)
    have hMA1head : (M ++ A1).head? = M.head? := List.head?_append_of_ne_nil _ hMne
    refine ⟨?_, ?_, ?_⟩
    · refine ip0_append ipA2 (ip0_append ipM ipA1 (fun z hz hz' => dA1M z hz' hz) ?_) ?_ ?_
      · intro z hz w hw
        obtain ⟨a, c, ha, hc, hac, hzR⟩ := hMmem z hz
        obtain ⟨h0, hxy, hn, hy, hwR⟩ := exit_mem hE1 hw
        rw [F1 hR hac hxy (ne_of_notin ha hc hy) hzR hwR, hA1, head_take_pos h0]
        constructor
        · rintro ⟨s, hs1, hs2⟩
          rw [take_appN hR hxy hn hw] at hs2
          obtain ⟨rfl, h2⟩ := hs2
          exact ⟨(flatT_appN_last hR _ hnd hch h2T hl hz).mp hs1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨x1, (flatT_appN_last hR _ hnd hch h2T hl hz).mpr h1, ⟨y1, hxy, h2⟩⟩
      · intro z hz hz'
        rcases List.mem_append.mp hz' with h | h
        · exact dA2M z (List.mem_reverse.mp hz) h
        · exact dA2A1 z (List.mem_reverse.mp hz) h
      · intro z hz w hw
        have hz' := List.mem_reverse.mp hz
        obtain ⟨h0, hxy, hn, hy, hzR⟩ := exit_mem hE2 hz'
        rw [hA2last, if_neg (by omega), hMA1head]
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨a, c, ha, hc, hac, hwR⟩ := hMmem w hw
          rw [F1 hR hxy hac (fun e => ne_of_notin ha hc hy e.symm) hzR hwR]
          constructor
          · rintro ⟨s, hs1, hs2⟩
            rw [take_appN hR hxy hn hz'] at hs1
            obtain ⟨rfl, h1⟩ := hs1
            exact ⟨h1, (flatT_appN_head hR _ b t hnd hch hw).mp hs2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨x2, ⟨y2, hxy, h1⟩, (flatT_appN_head hR _ b t hnd hch hw).mpr h2⟩
        · obtain ⟨h0', hxy', hn', -, hwR⟩ := exit_mem hE1 hw
          rw [F1 hR hxy hxy' (fun e => hdiff h0' h0 e.symm) hzR hwR]
          constructor
          · rintro ⟨s, hs1, hs2⟩
            rw [take_appN hR hxy hn hz'] at hs1
            rw [take_appN hR hxy' hn' hw] at hs2
            exact absurd (hs2.1.symm.trans hs1.1) hx12
          · rintro ⟨-, h2⟩
            exact absurd (List.mem_of_head? h2) (dA1M w hw)
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨-, hxy, -, -, hzR⟩ := exit_mem hE2 (List.mem_reverse.mp hz)
        exact ⟨x2, y2, hxy, hzR⟩
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨a, c, -, -, hac, hzR⟩ := hMmem z hz
        exact ⟨a, c, hac, hzR⟩
      · obtain ⟨-, hxy, -, -, hzR⟩ := exit_mem hE1 hz
        exact ⟨x1, y1, hxy, hzR⟩
    · intro z hz
      rcases hE1 with h1 | ⟨h0, hxy, hn, hy⟩
      · have hA10 : A1 = [] := by rw [hA1, h1]; simp
        rw [hA10, List.append_nil] at hz ⊢
        rw [List.getLast?_append_of_ne_nil _ hMne]
        simp only [Dset, if_pos h1]
        rcases List.mem_append.mp hz with hz | hz
        · have hz' := List.mem_reverse.mp hz
          obtain ⟨h0, hxy, hn, -, -⟩ := exit_mem hE2 hz'
          rw [take_appN hR hxy hn hz']
          constructor
          · rintro ⟨e, -⟩; exact absurd e hx12
          · intro h; exact absurd (List.mem_of_getLast? h) (dA2M z hz')
        · exact flatT_appN_last hR _ hnd hch h2T hl hz
      · have hA1ne : A1 ≠ [] := by
          rw [hA1]; intro h
          rw [List.take_eq_nil_iff] at h
          rcases h with h | h
          · omega
          · exact ne_nil hR hxy h
        rw [List.getLast?_append_of_ne_nil _ (by simp [hA1ne]),
          List.getLast?_append_of_ne_nil _ hA1ne, hA1, List.getLast?_take, if_neg (by omega),
          List.getElem?_eq_getElem (by omega), Option.some_or]
        simp only [Dset, if_neg (show ¬ n1 = 0 by omega), Set.mem_setOf_eq]
        rw [List.getElem?_eq_getElem (by omega)]
        constructor
        · rintro (h | h)
          · exact h
          · exfalso
            rw [List.getElem?_eq_getElem hn, Option.some_inj] at h
            subst h
            rcases List.mem_append.mp hz with hz | hz
            · obtain ⟨h0', hxy', -, -, hzR⟩ := exit_mem hE2 (List.mem_reverse.mp hz)
              exact hdiff h0 h0' (same_edge hR hxy hxy' (List.getElem_mem _) hzR)
            rcases List.mem_append.mp hz with hz | hz
            · obtain ⟨a, c, ha, hc, hac, hzR⟩ := hMmem _ hz
              exact ne_of_notin ha hc hy (same_edge hR hac hxy hzR (List.getElem_mem _))
            · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hz
              rw [List.getElem_take] at he
              have hi' : i < n1 := by rw [hA1, List.length_take] at hi; omega
              have := idx_inj (nd hR hxy) (by omega) hn he
              omega
        · intro h; exact Or.inl h
end q
end S58m
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
namespace S58m
section asm
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem exit_rev {T : List W} {x y : W} {n : ℕ} : Exit J R T.reverse x y n ↔ Exit J R T x y n := by
  unfold Exit; simp
theorem exit_len {T : List W} {x y : W} {n : ℕ} (h : Exit J R T x y n) :
    ((R x y).take n).length = n := by
  rcases h with rfl | ⟨-, -, h, -⟩
  · simp
  · rw [List.length_take]; omega
theorem assemble (hG : IsBerge G) (hR : IsAppearance J G R) (col : W → ZMod 2)
    (hcol : ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2))
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) {p₁ p₂ : V}
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂) {D1 D2 : Set V}
    (hd₁ : ∀ x ∈ D1, G.Adj p₁ x) (hd₂ : ∀ x ∈ D2, G.Adj p₂ x)
    (hoth : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x → (z = p₁ ∧ x ∈ D1) ∨ (z = p₂ ∧ x ∈ D2))
    {T : List W} (hnd : T.Nodup) (hch : T.IsChain J.Adj)
    {x1 x2 y1 y2 : W} {n1 n2 : ℕ} (hh : T.head? = some x2) (hl : T.getLast? = some x1)
    (hE1 : Exit J R T x1 y1 n1) (hE2 : Exit J R T x2 y2 n2)
    (hdiff : 0 < n1 → 0 < n2 → s(x1, y1) ≠ s(x2, y2))
    (hD1 : Dset J R x1 y1 n1 = D1) (hD2 : Dset J R x2 y2 n2 = D2)
    (h3 : 3 ≤ n1 + n2 + (flatT R T).length) :
    col x1 + (n1 : ZMod 2) + (col x2 + (n2 : ZMod 2)) = (P.length : ZMod 2) := by
  obtain ⟨hip, hap, hlast⟩ := q_props hR hnd hch hh hl hE1 hE2 hdiff
  obtain ⟨-, -, hlast'⟩ := q_props hR (List.nodup_reverse.mpr hnd) (chain_rev hch)
    (by rw [List.head?_reverse]; exact hl) (by rw [List.getLast?_reverse]; exact hh)
    (exit_rev.mpr hE2) (exit_rev.mpr hE1) (fun a b e => hdiff b a e.symm)
  set q := ((R x2 y2).take n2).reverse ++ (flatT R T ++ (R x1 y1).take n1) with hq
  have hqr : ((R x1 y1).take n1).reverse ++ (flatT R T.reverse ++ (R x2 y2).take n2) =
      q.reverse := by
    rw [hq, ← flatT_rev hR T hch]; simp
  rw [hqr] at hlast'
  have hqlen : q.length = n2 + (flatT R T).length + n1 := by
    rw [hq]; simp only [List.length_append, List.length_reverse, exit_len hE1, exit_len hE2]; omega
  have hqip : IsInducedPath G q := by
    rcases hip with h | h
    · exfalso
      have := congrArg List.length h
      simp only [List.length_nil] at this
      omega
    · exact h
  have hev := hole_even hG hP hqip (fun x hx hxq => hPd x hx (hap x hxq)) (by
      intro x hx y hy
      constructor
      · intro hxy
        rcases hoth x hx y (hap y hy) hxy with ⟨rfl, hyD⟩ | ⟨rfl, hyD⟩
        · right; exact ⟨h₁, (hlast y hy).mp (hD1 ▸ hyD)⟩
        · left
          refine ⟨h₂, ?_⟩
          have := (hlast' y (List.mem_reverse.mpr hy)).mp (hD2 ▸ hyD)
          rwa [List.getLast?_reverse] at this
      · rintro (⟨hx2, hy2⟩ | ⟨hx1, hy1⟩)
        · rw [h₂] at hx2; cases hx2
          apply hd₂; rw [← hD2]
          refine (hlast' y (List.mem_reverse.mpr hy)).mpr ?_
          rwa [List.getLast?_reverse]
        · rw [h₁] at hx1; cases hx1
          apply hd₁; rw [← hD1]
          exact (hlast y hy).mpr hy1) (by
      have := List.length_pos_iff.mpr hP.1
      omega)
  obtain ⟨rest, rfl⟩ : ∃ rest, T = x2 :: rest := by
    rcases T with _ | ⟨a, rest⟩
    · simp at hh
    · simp at hh; exact ⟨rest, by rw [hh]⟩
  have hfp := flatT_parity col hcol x2 rest hch
  have hgl : (x2 :: rest).getLast (by simp) = x1 := by
    rw [List.getLast?_eq_getLast (by simp)] at hl
    exact Option.some_inj.mp hl
  rw [hgl] at hfp
  obtain ⟨m, hm⟩ := hev
  have hc : ((P.length + q.length : ℕ) : ZMod 2) = 0 := by
    rw [hm]; push_cast; exact CharTwo.add_self_eq_zero _
  rw [hqlen] at hc
  push_cast at hc
  rw [hfp] at hc
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b h => by
    have := congrArg (· + b) h; simp only [zero_add] at this
    rw [← this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  apply h2
  rw [← hc]; ring
end asm
end S58m
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
namespace S58m
theorem walk_shortcut {W : Type*} (B : SimpleGraph W) {u v : W} (w : B.Walk u v)
    (hw : w.length = B.dist u v) (i j : ℕ) (hij : i + 2 ≤ j) (hj : j ≤ w.length) :
    ¬ B.Adj (w.getVert i) (w.getVert j) := by
  intro h
  have := B.dist_le ((w.take i).append (SimpleGraph.Walk.cons h (w.drop j)))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at this
  omega
theorem path_of_reach {V : Type*} (H : SimpleGraph V) (X : Set V) {u v : V} (hu : u ∈ X)
    (hv : v ∈ X) (hr : (H.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ p : List V, IsInducedPath H p ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ z ∈ p, z ∈ X := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hlen : (w.support.map Subtype.val).length = w.length + 1 := by simp
  have hget : ∀ (i : ℕ) (hi : i < (w.support.map Subtype.val).length),
      (w.support.map Subtype.val)[i] = (w.getVert i).val := by
    intro i hi
    rw [List.getElem_map, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
  refine ⟨w.support.map Subtype.val, ⟨List.ne_nil_of_length_pos (by rw [hlen]; omega), ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact List.Nodup.map Subtype.val_injective (w.isPath_of_length_eq_dist hw).support_nodup
  · intro i j
    simp only [List.get_eq_getElem]
    rw [hget i.1 i.2, hget j.1 j.2]
    have hi : i.1 < w.length + 1 := hlen ▸ i.2
    have hj : j.1 < w.length + 1 := hlen ▸ j.2
    constructor
    · intro hadj
      have hadj' : (H.induce X).Adj (w.getVert i.1) (w.getVert j.1) := hadj
      by_contra hne
      push Not at hne
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact walk_shortcut _ w hw i.1 j.1 (by omega) (by omega) hadj'
      · rw [h] at hadj'; exact (H.induce X).irrefl hadj'
      · exact walk_shortcut _ w hw j.1 i.1 (by omega) (by omega) hadj'.symm
    · rintro (h | h)
      · have := w.adj_getVert_succ (i := i.1) (by omega)
        rw [h] at this; exact this
      · have := w.adj_getVert_succ (i := j.1) (by omega)
        rw [h] at this; exact this.symm
  · cases w <;> simp
  · rw [List.getLast?_eq_getElem?, hlen]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega), hget _ (by omega)]
    simp
  · intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨a, _, rfl⟩ := hz
    exact a.2
theorem two_le_of_ne {W : Type*} {T : List W} {a b : W} (ha : T.head? = some a)
    (hb : T.getLast? = some b) (hab : a ≠ b) : 2 ≤ T.length := by
  rcases T with _ | ⟨x, t⟩
  · simp at ha
  rcases t with _ | ⟨y, t⟩
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp
theorem jpath {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (S : Finset W) (hS : S.card ≤ 2) {a b : W} (ha : a ∉ S) (hb : b ∉ S) :
    ∃ T : List W, T.Nodup ∧ T.IsChain J.Adj ∧ T.head? = some a ∧ T.getLast? = some b ∧
      ∀ z ∈ T, z ∉ S := by
  have hc := hJ.2 S hS
  have ha' : a ∈ ((↑S : Set W)ᶜ) := by simpa using ha
  have hb' : b ∈ ((↑S : Set W)ᶜ) := by simpa using hb
  obtain ⟨p, hp, hpa, hpb, hpS⟩ := path_of_reach J _ ha' hb' (hc.preconnected ⟨a, ha'⟩ ⟨b, hb'⟩)
  refine ⟨p, hp.2.1, ?_, hpa, hpb, fun z hz => by simpa using hpS z hz⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  have := (hp.2.2 ⟨i, by omega⟩ ⟨i+1, hi⟩).2 (Or.inl rfl)
  simpa using this
theorem three_nbrs {W : Type*} {J : SimpleGraph W} [Fintype W] [DecidableEq W]
    (hJ : IsThreeConn J) (c a b : W)
    (ha : a ≠ c) (hb : b ≠ c) : ∃ x, J.Adj c x ∧ x ≠ a ∧ x ≠ b := by
  classical
  let S : Finset W := {a, b}
  have hS : S.card ≤ 2 := Finset.card_le_two
  have hconn := hJ.2 S hS
  have : ∃ w, w ≠ a ∧ w ≠ b ∧ w ≠ c := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset W) ⊆ {a, b, c} := by
      intro w _
      by_cases h1 : w = a
      · simp [h1]
      · by_cases h2 : w = b
        · simp [h2]
        · simp [hno w h1 h2]
    have := Finset.card_le_card hsub
    have h3 : ({a, b, c} : Finset W).card ≤ 3 := Finset.card_le_three
    have h4 := hJ.1
    rw [Finset.card_univ] at this
    omega
  obtain ⟨w, hwa, hwb, hwc⟩ := this
  have hcS : c ∈ ((↑S : Set W)ᶜ) := by simp [S, ha.symm, hb.symm]
  have hwS : w ∈ ((↑S : Set W)ᶜ) := by simp [S, hwa, hwb]
  obtain ⟨p⟩ := hconn.preconnected ⟨c, hcS⟩ ⟨w, hwS⟩
  cases p with
  | nil => exact (hwc rfl).elim
  | cons h q =>
    rename_i x
    have hx := x.2
    simp only [S, Set.mem_compl_iff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hx
    exact ⟨x.1, h, hx.1, hx.2⟩
section lists
variable {W : Type*} {J : SimpleGraph W}
theorem snoc_props {S : List W} {a t b : W} (hnd : S.Nodup) (hch : S.IsChain J.Adj)
    (hh : S.head? = some a) (hl : S.getLast? = some t) (hb : b ∉ S) (htb : J.Adj t b) :
    (S ++ [b]).Nodup ∧ (S ++ [b]).IsChain J.Adj ∧ (S ++ [b]).head? = some a ∧
      (S ++ [b]).getLast? = some b ∧ (S ++ [b]).length = S.length + 1 := by
  have hne : S ≠ [] := by rintro rfl; simp at hh
  refine ⟨?_, ?_, ?_, by simp, by simp⟩
  · rw [List.nodup_append]; refine ⟨hnd, by simp, ?_⟩
    intro x hx y hy; simp at hy; subst hy; rintro rfl; exact hb hx
  · rw [List.isChain_append]; refine ⟨hch, by simp, ?_⟩
    intro x hx y hy; rw [hl] at hx; simp at hx hy; subst hx; subst hy; exact htb
  · rw [List.head?_append_of_ne_nil _ hne]; exact hh
theorem cons_props {S : List W} {a s b : W} (hnd : S.Nodup) (hch : S.IsChain J.Adj)
    (hh : S.head? = some s) (hl : S.getLast? = some b) (ha : a ∉ S) (has : J.Adj a s) :
    (a :: S).Nodup ∧ (a :: S).IsChain J.Adj ∧ (a :: S).head? = some a ∧
      (a :: S).getLast? = some b ∧ (a :: S).length = S.length + 1 := by
  have hne : S ≠ [] := by rintro rfl; simp at hh
  refine ⟨List.nodup_cons.mpr ⟨ha, hnd⟩, ?_, rfl, ?_, by simp⟩
  · rw [List.isChain_cons]; refine ⟨?_, hch⟩
    intro y hy; rw [hh] at hy; simp at hy; subst hy; exact has
  · rw [List.getLast?_cons, hl]; rfl
end lists
end S58m
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
namespace S58m
section mainsec
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem z2_aux : ∀ cu cv a b L : ZMod 2, cu + cv = L → a + b = L → cv + a = cu + b := by decide
theorem exit_spec (hR : IsAppearance J G R) (col : W → ZMod 2)
    (hcc : ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2))
    {u v : W} {k : ℕ} (huv : J.Adj u v) (hk : k + 1 < (R u v).length) (e : W)
    (he : e = u ∨ e = v) :
    ∃ y n, J.Adj e y ∧ s(e, y) = s(u, v) ∧ 0 < n ∧ n < (R e y).length ∧
      Dset J R e y n = HDelta J R (Sum.inr (u, v, k)) ∧
      col e + (n : ZMod 2) = hcol col (Sum.inr (u, v, k)) := by
  rcases he with h | h
  · subst e
    refine ⟨v, k + 1, huv, rfl, by omega, hk, ?_, rfl⟩
    ext z
    simp [Dset, HDelta]
  · subst e
    refine ⟨u, (R u v).length - 1 - k, huv.symm, Sym2.eq_swap, by omega, ?_, ?_, ?_⟩
    · rw [(hR.1 u v huv).2, List.length_reverse]; omega
    · ext z
      simp only [Dset, if_neg (show ¬ (R u v).length - 1 - k = 0 by omega), HDelta,
        Set.mem_setOf_eq]
      rw [(hR.1 u v huv).2, List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)]
      rw [show (R u v).length - 1 - ((R u v).length - 1 - k - 1) = k + 1 by omega,
        show (R u v).length - 1 - ((R u v).length - 1 - k) = k by omega]
      exact Or.comm
    · simp only [SPGT.S58.hcol]
      apply z2_aux (col u) (col v) _ _ _ (hcc u v huv)
      rw [← Nat.cast_add]; congr 1; omega
theorem pick_end {u1 v1 u2 v2 : W} (huv : u1 ≠ v1) (hne : s(u1, v1) ≠ s(u2, v2)) :
    ∃ e, (e = u1 ∨ e = v1) ∧ e ≠ u2 ∧ e ≠ v2 := by
  by_contra h
  push Not at h
  apply hne
  by_cases h1 : u1 = u2
  · have := h v1 (Or.inr rfl) (fun e => huv (h1.trans e.symm))
    rw [h1, this]
  · have h2 := h u1 (Or.inl rfl) h1
    have h3 : v1 = u2 := by
      by_contra h3
      exact huv (h2.trans (h v1 (Or.inr rfl) h3).symm)
    rw [h2, h3, Sym2.eq_swap]
theorem mem_of_s {e y u v : W} (h : s(e, y) = s(u, v)) : (e = u ∨ e = v) ∧ (y = u ∨ y = v) := by
  have h1 : e ∈ s(u, v) := h ▸ Sym2.mem_mk_left e y
  have h2 : y ∈ s(u, v) := h ▸ Sym2.mem_mk_right e y
  exact ⟨Sym2.mem_iff.mp h1, Sym2.mem_iff.mp h2⟩
theorem nbr_exists [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (c : W) : ∃ x, J.Adj c x := by
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by have := hJ.1; omega) c
  obtain ⟨x, hx, -⟩ := three_nbrs hJ c b b hb hb
  exact ⟨x, hx⟩
theorem core [Fintype W] [DecidableEq W] (hG : IsBerge G)
    (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (c₁ c₂ : W ⊕ (W × W × ℕ)) (hc₁ : IsHVertex J R c₁) (hc₂ : IsHVertex J R c₂)
    (hnb : ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b))
    (hd₁ : ∀ x ∈ HDelta J R c₁, G.Adj p₁ x) (hd₂ : ∀ x ∈ HDelta J R c₂, G.Adj p₂ x)
    (hoth : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂))
    (hcase : (∃ w, c₂ = Sum.inl w) → (∃ w, c₁ = Sum.inl w))
    (col : W → ZMod 2) (hcc : ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) :
    hcol col c₁ + hcol col c₂ = (P.length : ZMod 2) := by
  have hlen : ∀ a b, J.Adj a b → R a b ≠ [] := fun a b h => ne_nil hR h
  rcases c₁ with w1 | ⟨u1, v1, k1⟩ <;> rcases c₂ with w2 | ⟨u2, v2, k2⟩
  · 
    have hw : w1 ≠ w2 := by
      rintro rfl
      obtain ⟨a, ha⟩ := nbr_exists hJ w1
      exact hnb ⟨w1, a, ha, Or.inl rfl, Or.inl rfl⟩
    have hna : ¬ J.Adj w1 w2 := fun h => hnb ⟨w1, w2, h, Or.inl rfl, Or.inr rfl⟩
    obtain ⟨m2, hm2, hm2w1⟩ := (fun ⟨x, h1, h2, _⟩ => ⟨x, h1, h2⟩ :
      (∃ x, J.Adj w2 x ∧ x ≠ w1 ∧ x ≠ w1) → ∃ x, J.Adj w2 x ∧ x ≠ w1)
      (three_nbrs hJ w2 w1 w1 hw hw)
    obtain ⟨m1, hm1, hm1m2, hm1w2⟩ := three_nbrs hJ w1 m2 w2 hm2w1 hw.symm
    obtain ⟨S, hSnd, hSch, hSh, hSl, hSF⟩ := jpath hJ ({w1, w2} : Finset W) Finset.card_le_two
      (a := m2) (b := m1) (by simp [hm2w1, hm2.ne.symm]) (by simp [hm1w2, hm1.ne.symm])
    have hS2 := two_le_of_ne hSh hSl hm1m2.symm
    have hw1S : w1 ∉ S := fun h => hSF _ h (by simp)
    have hw2S : w2 ∉ S := fun h => hSF _ h (by simp)
    obtain ⟨a1, a2, a3, a4, a5⟩ := snoc_props hSnd hSch hSh hSl hw1S hm1.symm
    obtain ⟨b1, b2, b3, b4, b5⟩ := cons_props a1 a2 a3 a4
      (by simp [hw2S, hw.symm]) hm2
    have hfl := flatT_len_ge (R := R) _ b2 hlen
    have := assemble hG hR col hcc P hP hPd h₁ h₂ hd₁ hd₂ hoth b1 b2 b3 b4 (Or.inl rfl : Exit J R _ w1 w1 0) (Or.inl rfl : Exit J R _ w2 w2 0)
      (by omega) (by ext; simp [Dset, HDelta]) (by ext; simp [Dset, HDelta]) (by omega)
    simpa [hcol] using this
  · 
    obtain ⟨huv, hk⟩ := hc₂
    have hwu : w1 ≠ u2 := fun h => hnb ⟨u2, v2, huv, Or.inl h, rfl⟩
    have hwv : w1 ≠ v2 := fun h => hnb ⟨u2, v2, huv, Or.inr h, rfl⟩
    obtain ⟨z, hz, hzu, hzv⟩ := three_nbrs hJ w1 u2 v2 hwu.symm hwv.symm
    obtain ⟨S, hSnd, hSch, hSh, hSl, hSF⟩ := jpath hJ ({v2, w1} : Finset W) Finset.card_le_two
      (a := u2) (b := z) (by simp [huv.ne, hwu.symm]) (by simp [hzv, hz.ne.symm])
    have hS2 := two_le_of_ne hSh hSl hzu.symm
    have hw1S : w1 ∉ S := fun h => hSF _ h (by simp)
    have hv2S : v2 ∉ S := fun h => hSF _ h (by simp)
    obtain ⟨a1, a2, a3, a4, a5⟩ := snoc_props hSnd hSch hSh hSl hw1S hz.symm
    have hfl := flatT_len_ge (R := R) _ a2 hlen
    obtain ⟨y, n, hy, hs, hn0, hnL, hD, hpar⟩ := exit_spec hR col hcc huv hk u2 (Or.inl rfl)
    have hyv : y = v2 := by
      have := (mem_of_s hs).2
      rcases this with h | h
      · rw [h] at hy; exact absurd hy J.irrefl
      · exact h
    subst hyv
    have := assemble hG hR col hcc P hP hPd h₁ h₂ hd₁ hd₂ hoth a1 a2 a3 a4 (Or.inl rfl : Exit J R _ w1 w1 0)
      (Or.inr ⟨hn0, hy, hnL, by simp [hv2S, hwv.symm]⟩) (by omega)
      (by ext; simp [Dset, HDelta]) hD (by omega)
    rw [← hpar]
    simpa [hcol] using this
  · exact absurd (hcase ⟨w2, rfl⟩) (by rintro ⟨w, h⟩; cases h)
  · 
    obtain ⟨huv1, hk1⟩ := hc₁
    obtain ⟨huv2, hk2⟩ := hc₂
    have hne : s(u1, v1) ≠ s(u2, v2) := fun e => hnb ⟨u1, v1, huv1, rfl, e.symm⟩
    obtain ⟨e1, he1, he1u, he1v⟩ := pick_end huv1.ne hne
    obtain ⟨e2, he2, he2u, he2v⟩ := pick_end huv2.ne (fun e => hne e.symm)
    obtain ⟨y1, n1, hy1, hs1, hn10, hn1L, hD1, hpar1⟩ := exit_spec hR col hcc huv1 hk1 e1 he1
    obtain ⟨y2, n2, hy2, hs2, hn20, hn2L, hD2, hpar2⟩ := exit_spec hR col hcc huv2 hk2 e2 he2
    have hy1m := (mem_of_s hs1).2
    have hy2m := (mem_of_s hs2).2
    have he2y1 : e2 ≠ y1 := by rintro rfl; rcases hy1m with h | h <;> simp_all
    have he1y2 : e1 ≠ y2 := by rintro rfl; rcases hy2m with h | h <;> simp_all
    have he12 : e2 ≠ e1 := by rintro rfl; rcases he1 with h | h <;> simp_all
    obtain ⟨T, hTnd, hTch, hTh, hTl, hTF⟩ := jpath hJ ({y1, y2} : Finset W) Finset.card_le_two
      (a := e2) (b := e1) (by simp [he2y1, hy2.ne]) (by simp [hy1.ne, he1y2])
    have hT2 := two_le_of_ne hTh hTl he12
    have hfl := flatT_len_ge (R := R) _ hTch hlen
    have := assemble hG hR col hcc P hP hPd h₁ h₂ hd₁ hd₂ hoth hTnd hTch hTh hTl
      (Or.inr ⟨hn10, hy1, hn1L, fun h => hTF _ h (by simp)⟩)
      (Or.inr ⟨hn20, hy2, hn2L, fun h => hTF _ h (by simp)⟩)
      (fun _ _ => by rw [hs1, hs2]; exact hne) hD1 hD2 (by omega)
    rw [← hpar1, ← hpar2]
    exact this
theorem main [Fintype W] [DecidableEq W] (hG : IsBerge G)
    (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (c₁ c₂ : W ⊕ (W × W × ℕ)) (hc₁ : IsHVertex J R c₁) (hc₂ : IsHVertex J R c₂)
    (hnb : ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b))
    (hd₁ : ∀ x ∈ HDelta J R c₁, G.Adj p₁ x) (hd₂ : ∀ x ∈ HDelta J R c₂, G.Adj p₂ x)
    (hoth : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂)) :
    ∀ col : W → ZMod 2, (∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) →
      hcol col c₁ + hcol col c₂ = (P.length : ZMod 2) := by
  intro col hcc
  by_cases hcase : (∃ w, c₂ = Sum.inl w) → (∃ w, c₁ = Sum.inl w)
  · exact core hG hJ hR P hP hPd p₁ p₂ h₁ h₂ c₁ c₂ hc₁ hc₂ hnb hd₁ hd₂ hoth hcase col hcc
  · push Not at hcase
    obtain ⟨⟨w, hw⟩, -⟩ := hcase
    have := core hG hJ hR P.reverse (ip_reverse hP)
      (fun z hz => hPd z (List.mem_reverse.mp hz)) p₂ p₁
      (by rw [List.head?_reverse]; exact h₂) (by rw [List.getLast?_reverse]; exact h₁)
      c₂ c₁ hc₂ hc₁ (fun ⟨a, b, h, h1, h2⟩ => hnb ⟨a, b, h, h2, h1⟩) hd₂ hd₁
      (fun z hz x hx hzx => (hoth z (List.mem_reverse.mp hz) x hx hzx).symm)
      (fun _ => ⟨w, hw⟩) col hcc
    rw [List.length_reverse] at this
    rw [add_comm]; exact this
end mainsec
end S58m
open S58m StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (c₁ c₂ : W ⊕ (W × W × ℕ)) (hc₁ : IsHVertex J R c₁) (hc₂ : IsHVertex J R c₂)
    (hnb : ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b))
    (hd₁ : ∀ x ∈ HDelta J R c₁, G.Adj p₁ x) (hd₂ : ∀ x ∈ HDelta J R c₂, G.Adj p₂ x)
    (hoth : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂))  :
    ∀ col : W → ZMod 2, (∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) →
      hcol col c₁ + hcol col c₂ = (P.length : ZMod 2) :=
  S58m.main hG hJ hR P hP hPd p₁ p₂ h₁ h₂ c₁ c₂ hc₁ hc₂ hnb hd₁ hd₂ hoth
