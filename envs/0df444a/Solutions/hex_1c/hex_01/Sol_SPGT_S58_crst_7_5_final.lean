-- Prove2me | solution 1 for SPGT.S58.crst_7_5_final
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:27:06.857878+00:00
-- url     : https://prove2.me/submissions/bfb4fc8c-37ab-431e-a765-db3dc4dbd7b2

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_3d.hex_0e.Def_SPGT_S58f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Theorems.hex_48.hex_a8.Thm_SPGT_Tools_lemma_2_2
import Theorems.hex_4b.hex_3a.Thm_SPGT_Tools_lemma_4_2
import Theorems.hex_86.hex_34.Thm_SPGT_Tools_lemma_4_3
import Theorems.hex_af.hex_78.Thm_SPGT_Tools_lemma_4_6
import Theorems.hex_92.hex_80.Thm_SPGT_S58_crst_7_5_claim1
section
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section general
variable {V : Type*}
theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem head_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.head? = some l[i] ↔ i = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    exact ((hnd.getElem_inj_iff).mp (Option.some_inj.mp h)).symm
  · rintro rfl; rfl
theorem last_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.getLast? = some l[i] ↔ i + 1 = l.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
    omega
  · intro h
    congr 2
    omega
theorem ip_append {G : SimpleGraph V} {p q : List V} (hp : IsInducedPath G p)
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
      rw [hc _ (List.getElem_mem hi) _ (List.getElem_mem hk), last_iff hnd hi, head_iff hnd' hk]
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
theorem ip_reverse {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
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
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : t < p.length) : IsInducedPath G (p.drop t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    simp only [List.get_eq_getElem, List.getElem_drop]
    have := hA ⟨t + i, by omega⟩ ⟨t + j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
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
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  have := ip_append (ip_single G w) h (by simpa using hw) (by
    intro x hx y hy
    simp at hx; subst hx
    simp [hadj y hy])
  simpa using this
theorem ip_append_single {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) :=
  ip_append h (ip_single G w) (by intro x hx hx'; simp at hx'; subst hx'; exact hw hx) (by
    intro x hx y hy
    simp at hy; subst hy
    simp [hadj x hx])
theorem hole_even {G : SimpleGraph V} (hG : IsBerge G) {p q : List V} (hp : IsInducedPath G p)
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
        hc _ (List.getElem_mem _) _ (List.getElem_mem _), last_iff hp.2.1, head_iff hq.2.1,
        head_iff hp.2.1, last_iff hq.2.1]
      omega) (by omega)
  have := hh.even hG.1
  have e : p.length - 1 + (q.length - 1) + 2 = p.length + q.length := by omega
  rw [e] at this
  exact this
theorem mem_interior {l : List V} (hnd : l.Nodup) {v : V} :
    v ∈ l.tail.dropLast ↔ v ∈ l ∧ l.head? ≠ some v ∧ l.getLast? ≠ some v := by
  rcases l with _ | ⟨x, t⟩
  · simp
  · simp only [List.tail_cons, List.head?_cons, ne_eq, Option.some.injEq, List.mem_cons]
    rcases List.eq_nil_or_concat t with ht | ⟨m, y, ht⟩
    · subst ht; simp [eq_comm]
    · rw [List.concat_eq_append] at ht
      subst ht
      have hl : (x :: (m ++ [y])).getLast? = some y := by
        rw [← List.cons_append, List.getLast?_append]; simp
      rw [hl]
      simp only [List.dropLast_concat, Option.some.injEq]
      rw [List.nodup_cons, List.nodup_append] at hnd
      simp only [List.mem_append, List.mem_singleton, not_or] at hnd
      constructor
      · intro hv
        refine ⟨Or.inr (List.mem_append_left _ hv), ?_, ?_⟩
        · rintro rfl; exact hnd.1.1 hv
        · rintro rfl; exact hnd.2.2.2 _ hv _ (by simp) rfl
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1.symm h2
        · rw [List.mem_append] at h1
          rcases h1 with h1 | h1
          · exact h1
          · simp at h1; exact absurd h1.symm h3
theorem mem_split {l : List V} {v : V} (hv : v ∈ l) :
    l.head? = some v ∨ l.getLast? = some v ∨ v ∈ l.tail.dropLast := by
  rcases l with _ | ⟨x, t⟩
  · simp at hv
  · rcases List.mem_cons.mp hv with rfl | hv'
    · left; rfl
    · right
      rcases List.eq_nil_or_concat t with ht | ⟨m, y, ht⟩
      · subst ht; simp at hv'
      · rw [List.concat_eq_append] at ht
        subst ht
        rw [List.mem_append] at hv'
        rcases hv' with h | h
        · right; simpa using h
        · left; simp at h; subst h
          rw [← List.cons_append, List.getLast?_append]; simp
end general
end SPGT.S58I
end
section
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section app
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem rev (hR : IsAppearance J G R) {a b : W} (h : J.Adj a b) : R b a = (R a b).reverse :=
  (hR.1 a b h).2
theorem mem_rev (hR : IsAppearance J G R) {a b : W} (h : J.Adj a b) {x : V} :
    x ∈ R b a ↔ x ∈ R a b := by
  rw [rev hR h, List.mem_reverse]
theorem rung_ip (hR : IsAppearance J G R) {a b : W} (h : J.Adj a b) : IsInducedPath G (R a b) :=
  (hR.1 a b h).1
theorem rung_ne (hR : IsAppearance J G R) {a b : W} (h : J.Adj a b) : R a b ≠ [] :=
  (hR.1 a b h).1.1
theorem same_edge (hR : IsAppearance J G R) {a b c d : W} (h1 : J.Adj a b) (h2 : J.Adj c d)
    {x : V} (hx1 : x ∈ R a b) (hx2 : x ∈ R c d) : s(a, b) = s(c, d) := by
  by_contra hne
  exact hR.2.1 a b c d h1 h2 hne x hx1 hx2
theorem sym2_cases {a b c d : W} (h : s(a, b) = s(c, d)) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  Sym2.eq_iff.mp h
theorem mem_of_head {l : List V} {x : V} (h : l.head? = some x) : x ∈ l := List.mem_of_head? h
theorem mem_of_last {l : List V} {x : V} (h : l.getLast? = some x) : x ∈ l :=
  List.mem_of_getLast? h
theorem memN (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V} (hz : z ∈ R u v) :
    z ∈ appN J R u ↔ (R u v).head? = some z := by
  constructor
  · rintro ⟨w, huw, hh⟩
    by_cases hvw : v = w
    · subst hvw; exact hh
    · exfalso
      have hne : s(u, v) ≠ s(u, w) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
        · exact hvw h
        · exact huw.ne h
      exact hR.2.1 u v u w huv huw hne z hz (List.mem_of_head? hh)
  · intro hh; exact ⟨v, huv, hh⟩
theorem memN' (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V} (hz : z ∈ R u v) :
    z ∈ appN J R v ↔ (R u v).getLast? = some z := by
  have hz' : z ∈ R v u := (mem_rev hR huv).mpr hz
  rw [memN hR huv.symm hz', rev hR huv, List.head?_reverse]
theorem headN (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V}
    (h : (R u v).head? = some z) : z ∈ appN J R u := ⟨v, huv, h⟩
theorem lastN (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V}
    (h : (R u v).getLast? = some z) : z ∈ appN J R v :=
  (memN' hR huv (mem_of_last h)).mpr h
theorem appN_end (hR : IsAppearance J G R) {a b c : W} (hab : J.Adj a b) {x : V}
    (hx : x ∈ R a b) (hc : x ∈ appN J R c) : c = a ∨ c = b := by
  obtain ⟨d, hcd, hh⟩ := hc
  rcases sym2_cases (same_edge hR hcd hab (mem_of_head hh) hx) with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr h1
theorem appN_mem (hR : IsAppearance J G R) {c : W} {x : V} (hc : x ∈ appN J R c) :
    ∃ d, J.Adj c d ∧ x ∈ R c d ∧ (R c d).head? = some x := by
  obtain ⟨d, hcd, hh⟩ := hc
  exact ⟨d, hcd, mem_of_head hh, hh⟩
theorem appVerts_of (hR : IsAppearance J G R) {a b : W} (hab : J.Adj a b) {x : V}
    (hx : x ∈ R a b) : x ∈ appVerts J R := ⟨a, b, hab, hx⟩
theorem adj_cross (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d)
    (hne : s(a, b) ≠ s(c, d)) {x y : V} (hx : x ∈ R a b) (hy : y ∈ R c d) (hxy : G.Adj x y) :
    ∃ t, (t = a ∨ t = b) ∧ (t = c ∨ t = d) ∧ x ∈ appN J R t ∧ y ∈ appN J R t := by
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := by rintro rfl; exact hne rfl
    have := (hR.2.2.2.1 a b d hab hcd hbd x hx y hy).mp hxy
    exact ⟨a, Or.inl rfl, Or.inl rfl, headN hR hab this.1, headN hR hcd this.2⟩
  by_cases had : a = d
  · subst had
    have hy' : y ∈ R a c := (mem_rev hR hcd).mpr hy
    have hbc : b ≠ c := by rintro rfl; exact hne Sym2.eq_swap
    have := (hR.2.2.2.1 a b c hab hcd.symm hbc x hx y hy').mp hxy
    exact ⟨a, Or.inl rfl, Or.inr rfl, headN hR hab this.1, headN hR hcd.symm this.2⟩
  by_cases hbc : b = c
  · subst hbc
    have hx' : x ∈ R b a := (mem_rev hR hab).mpr hx
    have had' : a ≠ d := had
    have := (hR.2.2.2.1 b a d hab.symm hcd had' x hx' y hy).mp hxy
    exact ⟨b, Or.inr rfl, Or.inl rfl, headN hR hab.symm this.1, headN hR hcd this.2⟩
  by_cases hbd : b = d
  · subst hbd
    have hx' : x ∈ R b a := (mem_rev hR hab).mpr hx
    have hy' : y ∈ R b c := (mem_rev hR hcd).mpr hy
    have hac' : a ≠ c := hac
    have := (hR.2.2.2.1 b a c hab.symm hcd.symm hac' x hx' y hy').mp hxy
    exact ⟨b, Or.inr rfl, Or.inr rfl, headN hR hab.symm this.1, headN hR hcd.symm this.2⟩
  exact absurd hxy (hR.2.2.1 a b c d hab hcd hac had hbc hbd x hx y hy)
theorem adjN (hR : IsAppearance J G R) {t : W} {x y : V} (hx : x ∈ appN J R t)
    (hy : y ∈ appN J R t) (hxy : x ≠ y) : G.Adj x y := by
  obtain ⟨a, hta, hxa⟩ := hx
  obtain ⟨b, htb, hyb⟩ := hy
  have hab : a ≠ b := by rintro rfl; rw [hxa] at hyb; exact hxy (Option.some_inj.mp hyb)
  exact (hR.2.2.2.1 t a b hta htb hab x (mem_of_head hxa) y (mem_of_head hyb)).mpr ⟨hxa, hyb⟩
theorem nadj_disj (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d)
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) {x y : V} (hx : x ∈ R a b)
    (hy : y ∈ R c d) : ¬ G.Adj x y :=
  hR.2.2.1 a b c d hab hcd h1 h2 h3 h4 x hx y hy
end app
end SPGT.S58I
end
section
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section chain
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
def Trk (J : SimpleGraph W) (T : List W) : Prop :=
  T.Nodup ∧ ∀ i (h : i + 1 < T.length), J.Adj T[i] T[i+1]
def chain (R : W → W → List V) : List W → List V
  | a :: b :: t => R a b ++ chain R (b :: t)
  | _ => []
theorem chain_cons2 (a b : W) (t : List W) : chain R (a :: b :: t) = R a b ++ chain R (b :: t) := rfl
theorem chain_single (a : W) : chain R [a] = [] := rfl
theorem Trk.tail {a : W} {t : List W} (h : Trk J (a :: t)) : Trk J t := by
  refine ⟨(List.nodup_cons.mp h.1).2, ?_⟩
  intro i hi
  have := h.2 (i + 1) (by simp; omega)
  simpa using this
theorem Trk.adj01 {a b : W} {t : List W} (h : Trk J (a :: b :: t)) : J.Adj a b := by
  have := h.2 0 (by simp)
  simpa using this
theorem Trk.notmem {a : W} {t : List W} (h : Trk J (a :: t)) : a ∉ t :=
  (List.nodup_cons.mp h.1).1
theorem Trk.cons {a : W} {t : List W} (h : Trk J t) (ha : a ∉ t)
    (hadj : ∀ b, t.head? = some b → J.Adj a b) : Trk J (a :: t) := by
  refine ⟨List.nodup_cons.mpr ⟨ha, h.1⟩, ?_⟩
  intro i hi
  rcases i with _ | i
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    apply hadj
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  · simp only [List.getElem_cons_succ]
    exact h.2 i (by simp at hi; omega)
theorem chain_mem (hR : IsAppearance J G R) : ∀ (T : List W), Trk J T → ∀ y ∈ chain R T,
    ∃ c d, c ∈ T ∧ d ∈ T ∧ J.Adj c d ∧ y ∈ R c d
  | [], _, y, hy => by simp [chain] at hy
  | [a], _, y, hy => by simp [chain] at hy
  | a :: b :: t, hT, y, hy => by
    rw [chain_cons2, List.mem_append] at hy
    rcases hy with hy | hy
    · exact ⟨a, b, by simp, by simp, hT.adj01, hy⟩
    · obtain ⟨c, d, hc, hd, hcd, hy⟩ := chain_mem hR (b :: t) hT.tail y hy
      exact ⟨c, d, List.mem_cons_of_mem _ hc, List.mem_cons_of_mem _ hd, hcd, hy⟩
theorem chain_ne (hR : IsAppearance J G R) (a b : W) (t : List W) (hT : Trk J (a :: b :: t)) :
    chain R (a :: b :: t) ≠ [] := by
  rw [chain_cons2]; simp [rung_ne hR hT.adj01]
theorem chain_head (hR : IsAppearance J G R) (a b : W) (t : List W) (hT : Trk J (a :: b :: t)) :
    (chain R (a :: b :: t)).head? = (R a b).head? := by
  rw [chain_cons2, List.head?_append_of_ne_nil _ (rung_ne hR hT.adj01)]
theorem chain_N_head (hR : IsAppearance J G R) (b : W) (t : List W) (hT : Trk J (b :: t))
    (y : V) (hy : y ∈ chain R (b :: t)) (hyN : y ∈ appN J R b) :
    (chain R (b :: t)).head? = some y := by
  rcases t with _ | ⟨c, t⟩
  · simp [chain] at hy
  rw [chain_head hR b c t hT]
  rw [chain_cons2, List.mem_append] at hy
  rcases hy with hy | hy
  · exact (memN hR hT.adj01 hy).mp hyN
  · exfalso
    obtain ⟨e, f, he, hf, hef, hy⟩ := chain_mem hR (c :: t) hT.tail y hy
    rcases appN_end hR hef hy hyN with rfl | rfl
    · exact hT.notmem he
    · exact hT.notmem hf
theorem chain_N_last (hR : IsAppearance J G R) : ∀ (T : List W), Trk J T → ∀ (z : W),
    T.getLast? = some z → ∀ y ∈ chain R T, y ∈ appN J R z → (chain R T).getLast? = some y
  | [], _, _, _, y, hy, _ => by simp [chain] at hy
  | [a], _, _, _, y, hy, _ => by simp [chain] at hy
  | a :: b :: t, hT, z, hz, y, hy, hyN => by
    rcases t with _ | ⟨c, t⟩
    · simp only [chain_cons2, chain_single, List.append_nil] at hy ⊢
      simp at hz; subst hz
      exact (memN' hR hT.adj01 hy).mp hyN
    · have hz' : (b :: c :: t).getLast? = some z := by
        rw [List.getLast?_cons_cons] at hz; exact hz
      have hzm : z ∈ c :: t := by
        rw [List.getLast?_cons_cons] at hz'; exact mem_of_last hz'
      have hza : z ≠ a := by
        rintro rfl; exact hT.notmem (List.mem_cons_of_mem _ hzm)
      have hzb : z ≠ b := by
        rintro rfl; exact hT.tail.notmem hzm
      rw [chain_cons2, List.mem_append] at hy
      rw [chain_cons2, List.getLast?_append_of_ne_nil _ (chain_ne hR b c t hT.tail)]
      rcases hy with hy | hy
      · rcases appN_end hR hT.adj01 hy hyN with h | h
        · exact absurd h hza
        · exact absurd h hzb
      · exact chain_N_last hR (b :: c :: t) hT.tail z hz' y hy hyN
theorem chain_head_N (hR : IsAppearance J G R) (a b : W) (t : List W) (hT : Trk J (a :: b :: t))
    (y : V) (hy : (chain R (a :: b :: t)).head? = some y) : y ∈ appN J R a := by
  rw [chain_head hR a b t hT] at hy
  exact headN hR hT.adj01 hy
theorem chain_last_N (hR : IsAppearance J G R) : ∀ (T : List W), Trk J T → ∀ (z : W),
    T.getLast? = some z → ∀ y, (chain R T).getLast? = some y → y ∈ appN J R z
  | [], _, _, _, y, hy => by simp [chain] at hy
  | [a], _, _, _, y, hy => by simp [chain] at hy
  | a :: b :: t, hT, z, hz, y, hy => by
    rcases t with _ | ⟨c, t⟩
    · simp only [chain_cons2, chain_single, List.append_nil] at hy
      simp at hz; subst hz
      exact lastN hR hT.adj01 hy
    · have hz' : (b :: c :: t).getLast? = some z := by
        rw [List.getLast?_cons_cons] at hz; exact hz
      rw [chain_cons2, List.getLast?_append_of_ne_nil _ (chain_ne hR b c t hT.tail)] at hy
      exact chain_last_N hR (b :: c :: t) hT.tail z hz' y hy
theorem chain_ip (hR : IsAppearance J G R) : ∀ (T : List W), Trk J T → 2 ≤ T.length →
    IsInducedPath G (chain R T)
  | [], _, h => by simp at h
  | [a], _, h => by simp at h
  | a :: b :: t, hT, _ => by
    rcases t with _ | ⟨c, t⟩
    · simp only [chain_cons2, chain_single, List.append_nil]
      exact rung_ip hR hT.adj01
    rw [chain_cons2]
    have hab := hT.adj01
    have ih := chain_ip hR (b :: c :: t) hT.tail (by simp)
    have hdis : ∀ x ∈ R a b, ∀ c' d', c' ∈ b :: c :: t → d' ∈ b :: c :: t → J.Adj c' d' →
        s(a, b) ≠ s(c', d') := by
      intro x _ c' d' hc hd _ he
      rcases sym2_cases he with ⟨h1, -⟩ | ⟨h1, -⟩
      · subst h1; exact hT.notmem hc
      · subst h1; exact hT.notmem hd
    apply ip_append (rung_ip hR hab) ih
    · intro x hx hx'
      obtain ⟨c', d', hc, hd, hcd, hx'⟩ := chain_mem hR _ hT.tail x hx'
      exact hdis x hx c' d' hc hd hcd (same_edge hR hab hcd hx hx')
    · intro x hx y hy
      obtain ⟨c', d', hc, hd, hcd, hy'⟩ := chain_mem hR _ hT.tail y hy
      constructor
      · intro hxy
        obtain ⟨t0, ht1, ht2, hxN, hyN⟩ :=
          adj_cross hR hab hcd (hdis x hx c' d' hc hd hcd) hx hy' hxy
        have ht0 : t0 = b := by
          rcases ht1 with rfl | rfl
          · rcases ht2 with rfl | rfl
            · exact absurd hc hT.notmem
            · exact absurd hd hT.notmem
          · rfl
        subst ht0
        exact ⟨(memN' hR hab hx).mp hxN, chain_N_head hR t0 (c :: t) hT.tail y hy hyN⟩
      · rintro ⟨h1, h2⟩
        have hxN := lastN hR hab h1
        have hyN := chain_head_N hR b c t hT.tail y h2
        apply adjN hR hxN hyN
        rintro rfl
        obtain ⟨c', d', hc, hd, hcd, hy'⟩ := chain_mem hR _ hT.tail x hy
        exact hdis x hx c' d' hc hd hcd (same_edge hR hab hcd hx hy')
theorem chain_len (hR : IsAppearance J G R) (col : W → ZMod 2)
    (hcol : ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) :
    ∀ (T : List W), Trk J T → ∀ a z, T.head? = some a → T.getLast? = some z → 2 ≤ T.length →
      ((chain R T).length : ZMod 2) = col a + col z
  | [], _, _, _, _, _, h => by simp at h
  | [a], _, _, _, _, _, h => by simp at h
  | a :: b :: t, hT, a', z, ha, hz, _ => by
    simp at ha; subst ha
    rcases t with _ | ⟨c, t⟩
    · simp only [chain_cons2, chain_single, List.append_nil]
      simp at hz; subst hz
      exact (hcol _ _ hT.adj01).symm
    · have hz' : (b :: c :: t).getLast? = some z := by
        rw [List.getLast?_cons_cons] at hz; exact hz
      rw [chain_cons2, List.length_append, Nat.cast_add,
        chain_len hR col hcol (b :: c :: t) hT.tail b z rfl hz' (by simp),
        ← hcol _ _ hT.adj01]
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination (col b) * h2
end chain
end SPGT.S58I
end
section
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section jp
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
theorem two_le_of_ne {W : Type*} {T : List W} {a b : W} (ha : T.head? = some a) (hb : T.getLast? = some b)
    (hab : a ≠ b) : 2 ≤ T.length := by
  rcases T with _ | ⟨x, t⟩
  · simp at ha
  rcases t with _ | ⟨y, t⟩
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp
theorem jpath {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (S : Finset W) (hS : S.card ≤ 2) {a b : W} (ha : a ∉ S) (hb : b ∉ S) :
    ∃ T, Trk J T ∧ T.head? = some a ∧ T.getLast? = some b ∧ ∀ z ∈ T, z ∉ S := by
  have hc := hJ.2 S hS
  have ha' : a ∈ ((↑S : Set W)ᶜ) := by simpa using ha
  have hb' : b ∈ ((↑S : Set W)ᶜ) := by simpa using hb
  obtain ⟨p, hp, hpa, hpb, hpS⟩ := path_of_reach J _ ha' hb' (hc.preconnected ⟨a, ha'⟩ ⟨b, hb'⟩)
  refine ⟨p, ⟨hp.2.1, ?_⟩, hpa, hpb, fun z hz => by simpa using hpS z hz⟩
  intro i hi
  have := (hp.2.2 ⟨i, by omega⟩ ⟨i+1, hi⟩).2 (Or.inl rfl)
  simpa using this
end jp
end SPGT.S58I
end
section
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section hole
variable {V : Type*} {G : SimpleGraph V}
theorem ip_head_adj {a : V} {l : List V} (h : IsInducedPath G (a :: l)) {y : V} (hy : y ∈ l) :
    G.Adj a y ↔ l.head? = some y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hnd : l.Nodup := (List.nodup_cons.mp h.2.1).2
  have := h.2.2 ⟨0, by simp⟩ ⟨i + 1, by simp; omega⟩
  simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at this
  rw [this, head_iff hnd hi]
  omega
theorem hole_glue (hG : IsBerge G) {s r c : V} {M C' : List V}
    (hM : IsInducedPath G (s :: M)) (hC : IsInducedPath G (s :: C')) (hC' : C' ≠ [])
    (hr : M.getLast? = some r) (hc : C'.getLast? = some c)
    (hd : ∀ x ∈ M, x ∉ C')
    (hadj : ∀ x ∈ M, ∀ y ∈ C', G.Adj x y ↔ x = r ∧ y = c)
    (h4 : 4 ≤ M.length + 1 + C'.length) : Even (M.length + 1 + C'.length) := by
  have hsC : s ∉ C' := (List.nodup_cons.mp hC.2.1).1
  have hsM : s ∉ M := (List.nodup_cons.mp hM.2.1).1
  have hM0 : M ≠ [] := by rintro rfl; simp at hr
  have hrM : r ∈ M := mem_of_last hr
  have key := hole_even hG hM (ip_reverse (ip_drop hC (t := 1) (by simp; exact List.length_pos_iff.mpr hC')))
  simp only [List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_reverse] at key
  have e : M.length + 1 + C'.length = M.length + 1 + C'.length := rfl
  apply key
  · intro x hx hx'
    rw [List.mem_reverse] at hx'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hsC hx'
    · exact hd x hx hx'
  · intro x hx y hy
    rw [List.mem_reverse] at hy
    rw [List.getLast?_cons, List.head?_reverse, List.getLast?_reverse, hc]
    rw [hr]
    simp only [Option.getD_some]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [ip_head_adj hC hy]
      simp only [List.head?_cons, Option.some.injEq]
      constructor
      · intro h; exact Or.inr ⟨by trivial, h⟩
      · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        · exact absurd (h1 ▸ hrM) hsM
        · exact h2
    · rw [hadj x hx y hy]
      simp only [List.head?_cons, Option.some.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1.symm, h2.symm⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
        · exact ⟨h1.symm, h2.symm⟩
        · exact absurd (h1 ▸ hx) hsM
  · simpa using h4
end hole
end SPGT.S58I
end
section
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section cf
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem cf_notmem (hR : IsAppearance J G R) {u v w : W} {t : List W} (huv : J.Adj u v)
    (huw : J.Adj u w) (hwv : w ≠ v) (hT : Trk J (w :: t)) (hu : u ∉ w :: t) :
    ∀ y ∈ chain R (u :: w :: t), y ∉ R u v := by
  intro y hy hy'
  rw [chain_cons2, List.mem_append] at hy
  rcases hy with hy | hy
  · rcases sym2_cases (same_edge hR huw huv hy hy') with ⟨-, h⟩ | ⟨h1, -⟩
    · exact hwv h
    · exact huv.ne h1
  · obtain ⟨c, d, hc, hd, hcd, hyc⟩ := chain_mem hR _ hT y hy
    rcases sym2_cases (same_edge hR hcd huv hyc hy') with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact hu hc
    · exact hu hd
theorem cf_N (hR : IsAppearance J G R) {u w : W} {t : List W}
    (huw : J.Adj u w) (hT : Trk J (w :: t)) (hu : u ∉ w :: t) :
    ∀ y ∈ chain R (u :: w :: t), y ∈ appN J R u → (R u w).head? = some y := by
  intro y hy hyN
  rw [chain_cons2, List.mem_append] at hy
  rcases hy with hy | hy
  · exact (memN hR huw hy).mp hyN
  · exfalso
    obtain ⟨c, d, hc, hd, hcd, hyc⟩ := chain_mem hR _ hT y hy
    rcases appN_end hR hcd hyc hyN with rfl | rfl
    · exact hu hc
    · exact hu hd
theorem cf_adj (hR : IsAppearance J G R) {u v w : W} {t : List W} (huv : J.Adj u v)
    (huw : J.Adj u w) (hwv : w ≠ v) (hT : Trk J (w :: t)) (hu : u ∉ w :: t)
    (hl : (w :: t).getLast? = some v) :
    ∀ y ∈ chain R (u :: w :: t), ∀ x ∈ R u v, G.Adj x y →
      ((R u v).head? = some x ∧ (R u w).head? = some y) ∨
      ((R u v).getLast? = some x ∧ (chain R (u :: w :: t)).getLast? = some y) := by
  intro y hy x hx hxy
  have hne : ∀ c d, c ∈ w :: t → d ∈ w :: t → s(u, v) ≠ s(c, d) := by
    intro c d hc hd he
    rcases sym2_cases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hu hc
    · exact hu hd
  rw [chain_cons2, List.mem_append] at hy
  rcases hy with hy | hy
  · have hne' : s(u, v) ≠ s(u, w) := by
      intro he
      rcases sym2_cases he with ⟨-, h⟩ | ⟨h, -⟩
      · exact hwv h.symm
      · exact huw.ne h
    obtain ⟨t0, h1, h2, hxN, hyN⟩ := adj_cross hR huv huw hne' hx hy hxy
    have : t0 = u := by
      rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · exact h2
        · exact absurd (h1.symm.trans h2) hwv.symm
    subst this
    exact Or.inl ⟨(memN hR huv hx).mp hxN, (memN hR huw hy).mp hyN⟩
  · obtain ⟨c, d, hc, hd, hcd, hyc⟩ := chain_mem hR _ hT y hy
    obtain ⟨t0, h1, h2, hxN, hyN⟩ := adj_cross hR huv hcd (hne c d hc hd) hx hyc hxy
    have : t0 = v := by
      rcases h1 with h1 | h1
      · subst h1; rcases h2 with h2 | h2
        · exact absurd (h2 ▸ hc) hu
        · exact absurd (h2 ▸ hd) hu
      · exact h1
    subst this
    refine Or.inr ⟨(memN' hR huv hx).mp hxN, ?_⟩
    have ht : t ≠ [] := by
      rintro rfl; simp at hl; exact hwv hl
    rcases t with _ | ⟨e, t⟩
    · exact absurd rfl ht
    rw [chain_cons2 u w, List.getLast?_append_of_ne_nil _ (chain_ne hR w e t hT)]
    exact chain_N_last hR _ hT t0 hl y hy hyN
theorem cf_ip (hR : IsAppearance J G R) {u w : W} {t : List W}
    (huw : J.Adj u w) (hT : Trk J (w :: t)) (hu : u ∉ w :: t) :
    Trk J (u :: w :: t) ∧ IsInducedPath G (chain R (u :: w :: t)) := by
  have hT' : Trk J (u :: w :: t) := Trk.cons hT hu (by intro b hb; simp at hb; subst hb; exact huw)
  exact ⟨hT', chain_ip hR _ hT' (by simp)⟩
theorem cf_app (hR : IsAppearance J G R) {T : List W} (hT : Trk J T) :
    ∀ y ∈ chain R T, y ∈ appVerts J R := by
  intro y hy
  obtain ⟨c, d, -, -, hcd, hyc⟩ := chain_mem hR T hT y hy
  exact appVerts_of hR hcd hyc
end cf
end SPGT.S58I
end
section
open StrongPerfectGraph.Main
namespace S58F
variable {V : Type*}
section comp
variable {G : SimpleGraph V}
theorem c_reach_inv {S P : Set V} (hP : ∀ b ∈ P, ∀ c ∈ S, G.Adj b c → c ∈ P) {p z : V}
    (hp : p ∈ S) (hz : z ∈ S) (hpP : p ∈ P)
    (h : (G.induce S).Reachable ⟨p, hp⟩ ⟨z, hz⟩) : z ∈ P := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨p, hp⟩ w → w.1 ∈ P := by
    intro w hw
    induction hw with
    | refl => exact hpP
    | tail _ hbc ih => exact hP _ ih _ (Subtype.prop _) hbc
  exact key _ h
theorem c_reach_mono {S T : Set V} (hST : S ⊆ T) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (h : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨u, hu⟩ w →
      Relation.ReflTransGen (G.induce T).Adj ⟨u, hST hu⟩ ⟨w.1, hST w.2⟩ := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail hbc
  exact key _ h
theorem c_reach_of_adj {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)
def RSet (G : SimpleGraph V) (X : Set V) (x : V) : Set V :=
  {z | ∃ (hx : x ∈ X) (hz : z ∈ X), (G.induce X).Reachable ⟨x, hx⟩ ⟨z, hz⟩}
theorem rset_sub {X : Set V} {x : V} : RSet G X x ⊆ X := fun _ ⟨_, hz, _⟩ => hz
theorem self_mem_rset {X : Set V} {x : V} (hx : x ∈ X) : x ∈ RSet G X x :=
  ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
theorem rset_reach {X : Set V} {x : V} (hx : x ∈ X) {z : V} (hz : z ∈ RSet G X x) :
    (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨z, hz⟩ := by
  obtain ⟨-, hzX, hr⟩ := hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ w : X, Relation.ReflTransGen (G.induce X).Adj ⟨x, hx⟩ w →
      ∃ hw : w.1 ∈ RSet G X x,
        (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨w.1, hw⟩ := by
    intro w hw
    induction hw with
    | refl => exact ⟨self_mem_rset hx, SimpleGraph.Reachable.refl _⟩
    | @tail b c hab hbc ih =>
      obtain ⟨hb, hrb⟩ := ih
      have hc : c.1 ∈ RSet G X x :=
        ⟨hx, c.2, (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hab.tail hbc)⟩
      exact ⟨hc, hrb.trans (c_reach_of_adj hb hc hbc)⟩
  obtain ⟨_, h⟩ := key ⟨z, hzX⟩ hr
  exact h
theorem rset_conn {X : Set V} {x : V} (hx : x ∈ X) : IsConnectedSet G (RSet G X x) := by
  intro u hu v hv
  exact (rset_reach hx hu).symm.trans (rset_reach hx hv)
theorem conn_reach {S T : Set V} (hS : IsConnectedSet G S) (hST : S ⊆ T) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ :=
  c_reach_mono hST hu hv (hS u hu v hv)
theorem rset_comp {X : Set V} {x : V} (hx : x ∈ X) : IsComponentOf G X (RSet G X x) := by
  refine ⟨⟨x, self_mem_rset hx⟩, rset_sub, rset_conn hx, ?_⟩
  intro D hRD hDX hD z hz
  exact ⟨hx, hDX hz, conn_reach hD hDX (hRD (self_mem_rset hx)) hz⟩
theorem comp_eq_rset {X C0 : Set V} (hC : IsComponentOf G X C0) {x : V} (hx : x ∈ C0) :
    C0 = RSet G X x := by
  have hxX := hC.2.1 hx
  have h1 : C0 ⊆ RSet G X x := fun z hz => ⟨hxX, hC.2.1 hz, conn_reach hC.2.2.1 hC.2.1 hx hz⟩
  exact Set.Subset.antisymm h1 (hC.2.2.2 _ h1 rset_sub (rset_conn hxX))
theorem comp_adj {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : G.Adj z y) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, c_reach_of_adj _ _ h⟩
theorem comp_reach {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : (G.induce X).Reachable ⟨z, hC.2.1 hz⟩ ⟨y, hy⟩) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, h⟩
theorem not_conn_split {S P Q : Set V} (hS : S = P ∪ Q) (hPQ : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) :
    ¬ IsConnectedSet G S := by
  intro hc
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  have hpS : p ∈ S := hS ▸ Or.inl hp
  have hqS : q ∈ S := hS ▸ Or.inr hq
  have := c_reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) hpS hqS hp (hc p hpS q hqS)
  exact Set.disjoint_left.1 hPQ this hq
theorem comp_sub_part {S P Q C0 : Set V} (hS : S = P ∪ Q)
    (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) (hC : IsComponentOf G S C0) {p : V}
    (hp : p ∈ C0) (hpP : p ∈ P) : C0 ⊆ P := by
  intro z hz
  exact c_reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) (hC.2.1 hp) (hC.2.1 hz) hpP
    (conn_reach hC.2.2.1 hC.2.1 hp hz)
end comp
section conn
variable {G : SimpleGraph V}
theorem rset_eq {X : Set V} {x y : V} (hy : y ∈ RSet G X x) : RSet G X y = RSet G X x := by
  obtain ⟨hx, hyX, hr⟩ := hy
  ext z; constructor
  · rintro ⟨_, hz, hr'⟩; exact ⟨hx, hz, hr.trans hr'⟩
  · rintro ⟨_, hz, hr'⟩; exact ⟨hyX, hz, hr.symm.trans hr'⟩
theorem rset_adj {X : Set V} {x y z : V} (hy : y ∈ RSet G X x) (hz : z ∈ X) (h : G.Adj y z) :
    z ∈ RSet G X x := by
  obtain ⟨hx, hyX, hr⟩ := hy
  exact ⟨hx, hz, hr.trans (c_reach_of_adj hyX hz h)⟩
theorem conn_hub {X : Set V} {z : V} (hz : z ∈ X)
    (h : ∀ x ∈ X, ∃ T ⊆ X, x ∈ T ∧ z ∈ T ∧ IsConnectedSet G T) : IsConnectedSet G X := by
  have key : ∀ x (hx : x ∈ X), (G.induce X).Reachable ⟨z, hz⟩ ⟨x, hx⟩ := by
    intro x hx
    obtain ⟨T, hTX, hxT, hzT, hT⟩ := h x hx
    exact c_reach_mono hTX hzT hxT (hT z hzT x hxT)
  intro u hu v hv
  exact (key u hu).symm.trans (key v hv)
theorem conn_union {S T : Set V} (hS : IsConnectedSet G S) (hT : IsConnectedSet G T) {x : V}
    (hxS : x ∈ S) (hxT : x ∈ T) : IsConnectedSet G (S ∪ T) := by
  apply conn_hub (z := x) (Or.inl hxS)
  intro y hy
  rcases hy with hy | hy
  · exact ⟨S, Set.subset_union_left, hy, hxS, hS⟩
  · exact ⟨T, Set.subset_union_right, hy, hxT, hT⟩
theorem conn_insert {Y : Set V} (hY : IsConnectedSet G Y) {y0 v : V}
    (hy0 : y0 ∈ Y) (hadj : G.Adj v y0) : IsConnectedSet G (insert v Y) := by
  have hsub : Y ⊆ insert v Y := Set.subset_insert v Y
  let f : G.induce Y →g G.induce (insert v Y) :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      map_rel' := fun h => h }
  have hv : ∀ a (ha : a ∈ Y), (G.induce (insert v Y)).Reachable ⟨v, Set.mem_insert v Y⟩
      ⟨a, hsub ha⟩ := by
    intro a ha
    have h1 : (G.induce (insert v Y)).Adj ⟨v, Set.mem_insert v Y⟩ ⟨y0, hsub hy0⟩ := hadj
    exact h1.reachable.trans ((hY y0 hy0 a ha).map f)
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | ha'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rfl
    · exact hv b hb'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hv a ha').symm
    · exact (hY a ha' b hb').map f
theorem conn_union_adj {S T : Set V} (hS : IsConnectedSet G S) (hT : IsConnectedSet G T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ T) (hxy : G.Adj x y) : IsConnectedSet G (S ∪ T) := by
  have h1 : IsConnectedSet G (insert y S) := conn_insert hS hx hxy.symm
  have he : S ∪ T = insert y S ∪ T := by
    ext w; simp only [Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inr hy
      · exact Or.inl h
      · exact Or.inr h
  rw [he]; exact conn_union h1 hT (Set.mem_insert _ _) hy
theorem conn_single (x : V) : IsConnectedSet G {x} := by
  intro u hu v hv
  simp only [Set.mem_singleton_iff] at hu hv
  subst hu; subst hv; rfl
theorem conn_of_chain : ∀ (l : List V),
    (∀ i (h : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'h)) →
    IsConnectedSet G {v | v ∈ l}
  | [], _ => by intro u hu; simp at hu
  | [x], _ => by
    intro u hu v hv
    simp only [List.mem_singleton, Set.mem_ofPred_eq] at hu hv
    subst hu; subst hv; rfl
  | x :: y :: l, h => by
    have ih := conn_of_chain (y :: l) (fun i hi => by
      have := h (i + 1) (by simp at hi ⊢; omega)
      simpa using this)
    have hxy : G.Adj x y := by simpa using h 0 (by simp)
    have := conn_insert ih (y0 := y) (by simp) hxy
    convert this using 1
    ext v; simp
theorem chain_of_ip {l : List V} (hl : IsInducedPath G l) :
    ∀ i (h : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'h) := by
  intro i h
  have := (hl.2.2 ⟨i, by omega⟩ ⟨i + 1, h⟩).2 (Or.inl rfl)
  simpa using this
theorem comp_eq_of_conn {X C : Set V} (hX : IsConnectedSet G X) (hC : IsComponentOf G X C) :
    C = X :=
  Set.Subset.antisymm hC.2.1 (hC.2.2.2 X hC.2.1 le_rfl hX)
theorem comp_meets {X P Q : Set V}
    (h : ∀ c ∈ X, ∃ T ⊆ X, c ∈ T ∧ IsConnectedSet G T ∧ (T ∩ P).Nonempty ∧ (T ∩ Q).Nonempty)
    (C : Set V) (hC : IsComponentOf G X C) : (C ∩ P).Nonempty ∧ (C ∩ Q).Nonempty := by
  obtain ⟨c, hc⟩ := hC.1
  obtain ⟨T, hTX, hcT, hT, ⟨p, hpT, hp⟩, ⟨q, hqT, hq⟩⟩ := h c (hC.2.1 hc)
  have hu : IsConnectedSet G (C ∪ T) := conn_union hC.2.2.1 hT hc hcT
  have hsub := hC.2.2.2 (C ∪ T) Set.subset_union_left (Set.union_subset hC.2.1 hTX) hu
  exact ⟨⟨p, hsub (Or.inr hpT), hp⟩, ⟨q, hsub (Or.inr hqT), hq⟩⟩
end conn
end S58F
end
section
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section App
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem app_ip (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : IsInducedPath G (R u v) :=
  (hR.1 u v h).1
theorem app_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : R v u = (R u v).reverse :=
  (hR.1 u v h).2
theorem app_ne (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : R u v ≠ [] :=
  (app_ip hR h).1
theorem app_mem_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) {y : V} :
    y ∈ R v u ↔ y ∈ R u v := by
  rw [app_rev hR h, List.mem_reverse]
theorem app_disj (hR : IsAppearance J G R) {u v w x : W} (h1 : J.Adj u v) (h2 : J.Adj w x)
    (hne : s(u, v) ≠ s(w, x)) {y : V} (hy : y ∈ R u v) : y ∉ R w x :=
  hR.2.1 u v w x h1 h2 hne y hy
theorem app_far (hR : IsAppearance J G R) {u v w x : W} (h1 : J.Adj u v) (h2 : J.Adj w x)
    (a : u ≠ w) (b : u ≠ x) (c : v ≠ w) (d : v ≠ x) {y z : V} (hy : y ∈ R u v)
    (hz : z ∈ R w x) : ¬ G.Adj y z :=
  hR.2.2.1 u v w x h1 h2 a b c d y hy z hz
theorem app_near (hR : IsAppearance J G R) {u v w : W} (h1 : J.Adj u v) (h2 : J.Adj u w)
    (hvw : v ≠ w) {y z : V} (hy : y ∈ R u v) (hz : z ∈ R u w) :
    G.Adj y z ↔ (R u v).head? = some y ∧ (R u w).head? = some z :=
  hR.2.2.2.1 u v w h1 h2 hvw y hy z hz
theorem app_head_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R v u).head? = (R u v).getLast? := by
  rw [app_rev hR h, List.head?_reverse]
theorem app_last_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R v u).getLast? = (R u v).head? := by
  rw [app_rev hR h, List.getLast?_reverse]
theorem app_memN (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V} (hz : z ∈ R u v) :
    z ∈ appN J R u ↔ (R u v).head? = some z := by
  constructor
  · rintro ⟨w, huw, hh⟩
    by_cases hvw : v = w
    · subst hvw; exact hh
    · exfalso
      have hne : s(u, v) ≠ s(u, w) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
        · exact hvw h
        · exact huw.ne h
      exact app_disj hR huv huw hne hz (List.mem_of_head? hh)
  · intro hh; exact ⟨v, huv, hh⟩
theorem app_memN' (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V}
    (hz : z ∈ R u v) : z ∈ appN J R v ↔ (R u v).getLast? = some z := by
  rw [app_memN hR huv.symm ((app_mem_rev hR huv).mpr hz), app_head_rev hR huv]
end App
section
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem unit_of_head_last {l : List V} (hnd : l.Nodup) {x : V} (h1 : l.head? = some x)
    (h2 : l.getLast? = some x) : l = [x] := by
  rcases l with _ | ⟨a, t⟩
  · simp at h1
  · simp at h1; subst h1
    rcases t with _ | ⟨b, t⟩
    · rfl
    · exfalso
      rw [List.getLast?_cons_cons] at h2
      exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? h2)
theorem cross_adj (hR : IsAppearance J G R) {p q p' q' : W} (h : J.Adj p q) (h' : J.Adj p' q')
    (hne : s(p, q) ≠ s(p', q')) {x y : V} (hx : x ∈ R p q) (hy : y ∈ R p' q') (hxy : G.Adj x y) :
    ∃ w a a', J.Adj w a ∧ J.Adj w a' ∧ a ≠ a' ∧ s(w, a) = s(p, q) ∧ s(w, a') = s(p', q') ∧
      (R w a).head? = some x ∧ (R w a').head? = some y := by
  by_cases h1 : p = p'
  · subst h1
    have hqq : q ≠ q' := by rintro rfl; exact hne rfl
    obtain ⟨hx1, hy1⟩ := (app_near hR h h' hqq hx hy).mp hxy
    exact ⟨p, q, q', h, h', hqq, rfl, rfl, hx1, hy1⟩
  by_cases h2 : p = q'
  · subst h2
    have hy' : y ∈ R p p' := (app_mem_rev hR h').mpr hy
    have hqq : q ≠ p' := by rintro rfl; exact hne (Sym2.eq_swap)
    obtain ⟨hx1, hy1⟩ := (app_near hR h h'.symm hqq hx hy').mp hxy
    exact ⟨p, q, p', h, h'.symm, hqq, rfl, Sym2.eq_swap, hx1, hy1⟩
  by_cases h3 : q = p'
  · subst h3
    have hx' : x ∈ R q p := (app_mem_rev hR h).mpr hx
    have hpp : p ≠ q' := h2
    obtain ⟨hx1, hy1⟩ := (app_near hR h.symm h' hpp hx' hy).mp hxy
    exact ⟨q, p, q', h.symm, h', hpp, Sym2.eq_swap, rfl, hx1, hy1⟩
  by_cases h4 : q = q'
  · subst h4
    have hx' : x ∈ R q p := (app_mem_rev hR h).mpr hx
    have hy' : y ∈ R q p' := (app_mem_rev hR h').mpr hy
    obtain ⟨hx1, hy1⟩ := (app_near hR h.symm h'.symm h1 hx' hy').mp hxy
    exact ⟨q, p, p', h.symm, h'.symm, h1, Sym2.eq_swap, Sym2.eq_swap, hx1, hy1⟩
  exact absurd hxy (app_far hR h h' h1 h2 h3 h4 hx hy)
theorem appVerts_mem {v : V} (hv : v ∈ appVerts J R) : ∃ p q, J.Adj p q ∧ v ∈ R p q := hv
theorem common_end {w a a' c s s' : W} (h1 : s(w, a) = s(c, s)) (h2 : s(w, a') = s(c, s'))
    (hss : s ≠ s') (hcs : c ≠ s) (hcs' : c ≠ s') : w = c ∧ a = s ∧ a' = s' := by
  rw [Sym2.eq_iff] at h1 h2
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  · exact ⟨h1, h1', h2'⟩
  · exact absurd (h1.symm.trans h2) hcs'
  · exact absurd (h2.symm.trans h1) hcs
  · exact absurd (h1.symm.trans h2) hss
theorem parity_triangle (hR : IsAppearance J G R) {c s s' : W} (h1 : J.Adj c s) (h2 : J.Adj c s')
    (h3 : J.Adj s s') (u1 : (R c s).length = 1) (u2 : (R c s').length = 1)
    (u3 : (R s s').length = 1) : False := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have c1 := hcol _ _ h1
  have c2 := hcol _ _ h2
  have c3 := hcol _ _ h3
  rw [u1, Nat.cast_one] at c1
  rw [u2, Nat.cast_one] at c2
  rw [u3, Nat.cast_one] at c3
  have h2z : (2 : ZMod 2) = 0 := rfl
  have : (1 : ZMod 2) = 0 := by
    linear_combination c1 + c2 + c3 + (2 - (col c + col s + col s')) * h2z
  exact absurd this (by decide)
theorem len_one_of {l : List V} (hnd : l.Nodup) {x : V} (h1 : l.head? = some x)
    (h2 : l.getLast? = some x) : l.length = 1 := by
  rw [unit_of_head_last hnd h1 h2]; rfl
theorem two_nbrs_N (hR : IsAppearance J G R) {c : W} {v z z' : V} (hv : v ∈ appVerts J R)
    (hz : z ∈ appN J R c) (hz' : z' ∈ appN J R c) (hzz : z ≠ z') (h1 : G.Adj v z)
    (h2 : G.Adj v z') : v ∈ appN J R c := by
  obtain ⟨p, q, hpq, hvpq⟩ := hv
  obtain ⟨s, hs, hzs⟩ := hz
  obtain ⟨s', hs', hzs'⟩ := hz'
  have hss : s ≠ s' := by rintro rfl; rw [hzs] at hzs'; exact hzz (Option.some_inj.mp hzs')
  have hzm : z ∈ R c s := List.mem_of_head? hzs
  have hzm' : z' ∈ R c s' := List.mem_of_head? hzs'
  have hne : s(c, s) ≠ s(c, s') := by
    intro he; rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
    · exact hss h
    · exact hs'.ne h
  by_cases e1 : s(p, q) = s(c, s)
  · exfalso
    have hv' : v ∈ R c s := by
      rcases Sym2.eq_iff.mp e1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [← hp, ← hq]; exact hvpq
      · rw [← hp, ← hq]; exact (app_mem_rev hR hpq).mpr hvpq
    obtain ⟨w, a, a', -, -, -, e, e', hx1, -⟩ := cross_adj hR hs hs' hne hv' hzm' h2
    obtain ⟨hw, ha, -⟩ := common_end e e' hss hs.ne hs'.ne
    rw [hw, ha, hzs] at hx1
    have : z = v := Option.some_inj.mp hx1
    rw [this] at h1; exact G.loopless.irrefl _ h1
  by_cases e2 : s(p, q) = s(c, s')
  · exfalso
    have hv' : v ∈ R c s' := by
      rcases Sym2.eq_iff.mp e2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [← hp, ← hq]; exact hvpq
      · rw [← hp, ← hq]; exact (app_mem_rev hR hpq).mpr hvpq
    obtain ⟨w, a, a', -, -, -, e, e', hx1, -⟩ := cross_adj hR hs' hs (Ne.symm hne) hv' hzm h1
    obtain ⟨hw, ha, -⟩ := common_end e e' (Ne.symm hss) hs'.ne hs.ne
    rw [hw, ha, hzs'] at hx1
    have : z' = v := Option.some_inj.mp hx1
    rw [this] at h2; exact G.loopless.irrefl _ h2
  obtain ⟨w, a, a', hwa, -, -, e, e', hx1, hy1⟩ := cross_adj hR hpq hs e1 hvpq hzm h1
  obtain ⟨w', b, b', hwb, -, -, f, f', hx2, hy2⟩ := cross_adj hR hpq hs' e2 hvpq hzm' h2
  rcases Sym2.eq_iff.mp e' with ⟨hw, -⟩ | ⟨hw, ha'⟩
  · rw [hw] at hwa hx1; exact ⟨a, hwa, hx1⟩
  rcases Sym2.eq_iff.mp f' with ⟨hw', -⟩ | ⟨hw', hb'⟩
  · rw [hw'] at hwb hx2; exact ⟨b, hwb, hx2⟩
  exfalso
  rw [hw, ha'] at hy1
  rw [hw', hb'] at hy2
  have u1 : (R c s).length = 1 := len_one_of (app_ip hR hs).2.1 hzs (by rw [← app_head_rev hR hs]; exact hy1)
  have u2 : (R c s').length = 1 := len_one_of (app_ip hR hs').2.1 hzs' (by rw [← app_head_rev hR hs']; exact hy2)
  have hpq1 : s(s, a) = s(s', b) := by rw [← hw, ← hw']; exact e.trans f.symm
  rcases Sym2.eq_iff.mp hpq1 with ⟨h, -⟩ | ⟨hb, ha⟩
  · exact hss h
  rw [hw, ha] at hwa hx1
  rw [hw', ← hb] at hx2
  have u3 : (R s s').length = 1 := len_one_of (app_ip hR hwa).2.1 hx1 (by rw [← app_head_rev hR hwa]; exact hx2)
  exact parity_triangle hR hs hs' hwa u1 u2 u3
end
end S58F
end
section
open StrongPerfectGraph.Main SPGT SPGT.S58 SPGT.S58I
namespace S58K
section general
variable {V : Type*}
theorem interior_iff {l : List V} (hnd : l.Nodup) {v : V} :
    v ∈ Interior l ↔ v ∈ l ∧ l.head? ≠ some v ∧ l.getLast? ≠ some v := by
  constructor
  · rintro ⟨i, hi0, hi1, hv⟩
    have hil : i < l.length := by omega
    rw [List.getElem?_eq_getElem hil, Option.some_inj] at hv
    subst hv
    refine ⟨List.getElem_mem _, ?_, ?_⟩
    · intro h; rw [head_iff hnd hil] at h; omega
    · intro h; rw [last_iff hnd hil] at h; omega
  · rintro ⟨hv, hh, hl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    refine ⟨i, ?_, ?_, List.getElem?_eq_getElem hi⟩
    · by_contra h0; exact hh ((head_iff hnd hi).mpr (by omega))
    · by_contra h0; exact hl ((last_iff hnd hi).mpr (by omega))
theorem conn_nbr {G : SimpleGraph V} {F : Set V} (hF : IsConnectedSet G F) {x y : V}
    (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y) : ∃ f ∈ F, G.Adj x f := by
  obtain ⟨p⟩ := hF x hx y hy
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ v _ h _ =>
    exact ⟨v.1, v.2, h⟩
theorem reach_in_Y {G : SimpleGraph V} {B Y : Set V}
    (hBY : ∀ v ∈ B, v ∉ Y → IsCompleteTo G v Y) {y z : V} (hyB : y ∈ B) (hzB : z ∈ B)
    (hy : y ∈ Y) (h : (Gᶜ.induce B).Reachable ⟨y, hyB⟩ ⟨z, hzB⟩) : z ∈ Y := by
  refine S58F.c_reach_inv (G := Gᶜ) (S := B) (P := Y) ?_ hyB hzB hy h
  intro b hb c hc hbc
  by_contra hcY
  have := hBY c hc hcY b hb
  rw [SimpleGraph.compl_adj] at hbc
  exact hbc.2 this.symm
theorem interior_reverse {l : List V} (hnd : l.Nodup) : Interior l.reverse = Interior l := by
  ext v
  rw [interior_iff (List.nodup_reverse.mpr hnd), interior_iff hnd, List.mem_reverse,
    List.head?_reverse, List.getLast?_reverse]
  tauto
end general
section prism
variable {W V : Type*}
theorem three_nbrs {J : SimpleGraph W} [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (c a b : W)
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
theorem two_of_three [Finite V] {s : Set V} (hs : s.ncard ≤ 1) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : (x ∉ s ∧ y ∉ s) ∨ (x ∉ s ∧ z ∉ s) ∨ (y ∉ s ∧ z ∉ s) := by
  rw [Set.ncard_le_one_iff (Set.toFinite s)] at hs
  by_cases hx : x ∈ s
  · right; right
    exact ⟨fun hy => hxy (hs hx hy), fun hz => hxz (hs hx hz)⟩
  · by_cases hy : y ∈ s
    · right; left; exact ⟨hx, fun hz => hyz (hs hy hz)⟩
    · left; exact ⟨hx, hy⟩
end prism
section app
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem head_ex (hR : IsAppearance J G R) {a b : W} (h : J.Adj a b) :
    ∃ z, (R a b).head? = some z := by
  rcases hl : R a b with _ | ⟨z, t⟩
  · exact absurd hl (rung_ne hR h)
  · exact ⟨z, rfl⟩
theorem heads_ne (hR : IsAppearance J G R) {c a b : W} (ha : J.Adj c a) (hb : J.Adj c b)
    (hab : a ≠ b) {x y : V} (hx : (R c a).head? = some x) (hy : (R c b).head? = some y) :
    x ≠ y := by
  rintro rfl
  rcases sym2_cases (same_edge hR ha hb (mem_of_head hx) (mem_of_head hy)) with ⟨-, h⟩ | ⟨h, -⟩
  · exact hab h
  · exact hb.ne h
theorem not_dom_app [Fintype W] [DecidableEq W] [Fintype V] (hR : IsAppearance J G R)
    (hJ : IsThreeConn J) {c₁ c₂ : W} (hc : J.Adj c₁ c₂) (h2 : 2 ≤ (R c₁ c₂).length) {y : V}
    (hy : y ∈ appVerts J R) : ¬ IsDominant J G R c₁ c₂ y := by
  intro hd
  have side : ∀ c d, J.Adj c d → ({x | x ∈ appN J R c ∧ ¬ G.Adj y x}.ncard ≤ 1) →
      y ∈ appN J R c := by
    intro c d hcd hs
    obtain ⟨x1, h1, h1d, -⟩ := three_nbrs hJ c d d hcd.ne' hcd.ne'
    obtain ⟨x2, h2', h2d, h21⟩ := three_nbrs hJ c d x1 hcd.ne' h1.ne'
    obtain ⟨z0, hz0⟩ := head_ex hR hcd
    obtain ⟨z1, hz1⟩ := head_ex hR h1
    obtain ⟨z2, hz2⟩ := head_ex hR h2'
    have n01 := heads_ne hR hcd h1 h1d.symm hz0 hz1
    have n02 := heads_ne hR hcd h2' h2d.symm hz0 hz2
    have n12 := heads_ne hR h1 h2' h21.symm hz1 hz2
    have m0 : z0 ∈ appN J R c := headN hR hcd hz0
    have m1 : z1 ∈ appN J R c := headN hR h1 hz1
    have m2 : z2 ∈ appN J R c := headN hR h2' hz2
    have adj_of : ∀ z ∈ appN J R c, z ∉ {x | x ∈ appN J R c ∧ ¬ G.Adj y x} → G.Adj y z := by
      intro z hz hn; by_contra hc'; exact hn ⟨hz, hc'⟩
    rcases two_of_three hs n01 n02 n12 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact S58F.two_nbrs_N hR hy m0 m1 n01 (adj_of _ m0 a) (adj_of _ m1 b)
    · exact S58F.two_nbrs_N hR hy m0 m2 n02 (adj_of _ m0 a) (adj_of _ m2 b)
    · exact S58F.two_nbrs_N hR hy m1 m2 n12 (adj_of _ m1 a) (adj_of _ m2 b)
  have y1 := side c₁ c₂ hc hd.1
  have y2 := side c₂ c₁ hc.symm hd.2
  obtain ⟨a, ha, hya⟩ := y1
  obtain ⟨b, hb, hyb⟩ := y2
  rcases sym2_cases (same_edge hR ha hb (mem_of_head hya) (mem_of_head hyb)) with ⟨h, -⟩ | ⟨h1, h2'⟩
  · exact hc.ne h
  · subst h1; subst h2'
    rw [rev hR hc, List.head?_reverse] at hyb
    have := S58F.len_one_of (rung_ip hR hc).2.1 hya hyb
    omega
end app
end S58K
end
section
open StrongPerfectGraph.Main SPGT SPGT.S58 SPGT.S58I
namespace S58K
section paths
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem ip_ends_nadj {l : List V} (hp : IsInducedPath G l) (h3 : 3 ≤ l.length) {a b : V}
    (ha : l.head? = some a) (hb : l.getLast? = some b) : ¬ G.Adj a b := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj] at ha
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj] at hb
  subst ha; subst hb
  intro h
  have := (hp.2.2 ⟨0, by omega⟩ ⟨l.length - 1, by omega⟩).mp (by simpa using h)
  simp at this; omega
theorem odd_cast {n : ℕ} (h : Odd n) : (n : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).mpr h
theorem noN12 (hR : IsAppearance J G R) {c₁ c₂ : W} (hc : J.Adj c₁ c₂)
    (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length) {a b : V}
    (ha : a ∈ appN J R c₁) (hb : b ∈ appN J R c₂) : ¬ G.Adj a b := by
  obtain ⟨s, hs, has⟩ := ha
  obtain ⟨s', hs', hbs'⟩ := hb
  intro hab
  have hnd := (rung_ip hR hc).2.1
  by_cases e : s(c₁, s) = s(c₂, s')
  · rcases sym2_cases e with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact hc.ne h
    · subst h1; subst h2
      rw [rev hR hc, List.head?_reverse] at hbs'
      exact ip_ends_nadj (rung_ip hR hc) h3 has hbs' hab
  obtain ⟨t, ht1, ht2, hat, hbt⟩ := adj_cross hR hs hs' e (mem_of_head has) (mem_of_head hbs') hab
  rcases ht1 with rfl | rfl <;> rcases ht2 with h | h
  · exact hc.ne h
  · subst h
    have hbm : b ∈ R t c₂ := (mem_rev hR hc).mp (mem_of_head hbs')
    have h1 := (memN hR hc hbm).mp hbt
    rw [rev hR hc, List.head?_reverse] at hbs'
    have := S58F.len_one_of hnd h1 hbs'
    omega
  · subst h
    have h1 := (memN' hR hc (mem_of_head has)).mp hat
    have := S58F.len_one_of hnd has h1
    omega
  · subst h
    have u1 := S58F.len_one_of (rung_ip hR hs).2.1 has ((memN' hR hs (mem_of_head has)).mp hat)
    have u2 := S58F.len_one_of (rung_ip hR hs').2.1 hbs' ((memN' hR hs' (mem_of_head hbs')).mp hbt)
    obtain ⟨col, hcol⟩ := hR.2.2.2.2
    have e1 := hcol _ _ hs
    have e2 := hcol _ _ hs'
    have e3 := hcol _ _ hc
    rw [u1] at e1; rw [u2] at e2; rw [odd_cast hodd] at e3
    have h2 : (2 : ZMod 2) = 0 := rfl
    have : (1 : ZMod 2) = 0 := by
      push_cast at e1 e2
      linear_combination -(e1 + e2 - e3) + (col t) * h2
    exact one_ne_zero this
theorem trk_append_single {T : List W} (hT : Trk J T) {x c : W} (hc : c ∉ T)
    (hl : T.getLast? = some x) (hadj : J.Adj x c) : Trk J (T ++ [c]) := by
  refine ⟨List.nodup_append.mpr ⟨hT.1, List.nodup_singleton c, ?_⟩, ?_⟩
  · intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hc ha
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases h : i + 1 < T.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h]
    exact hT.2 i h
  · have hi' : i + 1 = T.length := by omega
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simp only [List.getElem_singleton]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj] at hl
    have : T[i]'(by omega) = T[T.length - 1]'(by omega) := by congr 1; omega
    rw [this, hl]; exact hadj
theorem chain_append_single (x c : W) : ∀ (T : List W), T.getLast? = some x →
    chain R (T ++ [c]) = chain R T ++ R x c
  | [], h => by simp at h
  | [a], h => by
    simp at h; subst h
    simp [chain_cons2, chain_single]
  | a :: b :: t, h => by
    rw [List.getLast?_cons_cons] at h
    rw [show (a :: b :: t) ++ [c] = a :: b :: (t ++ [c]) by simp, chain_cons2,
      show b :: (t ++ [c]) = (b :: t) ++ [c] by simp, chain_append_single x c (b :: t) h,
      chain_cons2, List.append_assoc]
theorem cross_path [Fintype W] [DecidableEq W] (hR : IsAppearance J G R) (hJ : IsThreeConn J)
    {c₁ c₂ : W} (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length)
    {w p : W} (hw : J.Adj c₁ w) (hw2 : w ≠ c₂) (hp : J.Adj c₂ p) (hp1 : p ≠ c₁)
    {u v : V} (hu : (R c₁ w).head? = some u) (hv : (R c₂ p).head? = some v) :
    ∃ P : List V, IsInducedPath G P ∧ P.head? = some u ∧ P.getLast? = some v ∧
      Odd P.length ∧ (∀ z ∈ P, z ∈ appVerts J R) ∧ (∀ z ∈ P, z ∉ R c₁ c₂) ∧
      (∀ z ∈ P, z ∈ appN J R c₁ → P.head? = some z) ∧
      (∀ z ∈ P, z ∈ appN J R c₂ → P.getLast? = some z) := by
  classical
  have hS : ({c₁, c₂} : Finset W).card ≤ 2 := Finset.card_le_two
  obtain ⟨T', hT', hh, hl, hav⟩ := jpath hJ {c₁, c₂} hS (a := w) (b := p)
    (by simp [hw.ne', hw2]) (by simp [hp1, hp.ne'])
  have hc1T : c₁ ∉ T' := fun h => hav _ h (by simp)
  have hc2T : c₂ ∉ T' := fun h => hav _ h (by simp)
  have hT2 : Trk J (T' ++ [c₂]) := trk_append_single hT' hc2T hl hp.symm
  obtain ⟨t, rfl⟩ : ∃ t, T' = w :: t := by
    rcases T' with _ | ⟨a, t⟩
    · simp at hh
    · simp at hh; subst hh; exact ⟨t, rfl⟩
  have hc1T' : c₁ ∉ w :: (t ++ [c₂]) := by
    intro h
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h
    · exact hw.ne h
    · exact hc1T (List.mem_cons_of_mem _ h)
    · exact hc.ne (by simpa using h)
  have hT2' : Trk J (w :: (t ++ [c₂])) := by simpa using hT2
  obtain ⟨hT, hip⟩ := cf_ip hR hw hT2' hc1T'
  set P := chain R (c₁ :: w :: (t ++ [c₂])) with hPdef
  have hPeq : P = chain R (c₁ :: w :: t) ++ R p c₂ := by
    rw [hPdef, show c₁ :: w :: (t ++ [c₂]) = (c₁ :: w :: t) ++ [c₂] by simp]
    apply chain_append_single
    rw [List.getLast?_cons_cons]; exact hl
  have hlast : P.getLast? = some v := by
    rw [hPeq, List.getLast?_append_of_ne_nil _ (rung_ne hR hp.symm), rev hR hp,
      List.getLast?_reverse]
    exact hv
  have hTl : (c₁ :: w :: (t ++ [c₂])).getLast? = some c₂ := by
    rw [show c₁ :: w :: (t ++ [c₂]) = (c₁ :: w :: t) ++ [c₂] by simp, List.getLast?_append]; simp
  refine ⟨P, hip, ?_, hlast, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPdef, chain_head hR c₁ w _ hT]; exact hu
  · obtain ⟨col, hcol⟩ := hR.2.2.2.2
    have := chain_len hR col hcol _ hT c₁ c₂ rfl hTl (by simp)
    rw [← hPdef, hcol _ _ hc, odd_cast hodd] at this
    exact (ZMod.natCast_eq_one_iff_odd).mp this
  · exact cf_app hR hT
  · exact cf_notmem hR hc hw hw2 hT2' hc1T'
  · intro z hz hzN
    rw [hPdef, chain_head hR c₁ w _ hT]
    exact cf_N hR hw hT2' hc1T' z hz hzN
  · intro z hz hzN
    exact chain_N_last hR _ hT c₂ hTl z hz hzN
end paths
end S58K
end
section
open StrongPerfectGraph.Main SPGT SPGT.S58 SPGT.S58I
namespace S58K
section claim3
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem ncard_other [Fintype V] {s : Set V} (hs : s.ncard ≤ 1) {a b : V} (ha : a ∈ s) (hb : b ∈ s) :
    a = b := (Set.ncard_le_one_iff (Set.toFinite s)).mp hs ha hb
theorem last_ex {l : List V} (h : l ≠ []) : ∃ z, l.getLast? = some z := by
  rcases List.eq_nil_or_concat l with h' | ⟨m, z, rfl⟩
  · exact absurd h' h
  · exact ⟨z, by simp⟩
theorem claim3_side [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hR : IsAppearance J G R) (hJ : IsThreeConn J) {c₁ c₂ : W} (hc : J.Adj c₁ c₂)
    (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length) (Y : Set V)
    (hYc : IsConnectedSet Gᶜ Y) (hYapp : ∀ y ∈ Y, y ∉ appVerts J R)
    (hcl1 : {x | x ∈ appN J R c₁ ∧ ¬ IsCompleteTo G x Y}.ncard ≤ 1)
    (hcl2 : {x | x ∈ appN J R c₂ ∧ ¬ IsCompleteTo G x Y}.ncard ≤ 1)
    (hX2 : ∀ v ∈ appVerts J R, IsCompleteTo G v Y → v ∈ appN J R c₁ ∨ v ∈ appN J R c₂)
    {r1 : V} (hr1 : (R c₁ c₂).head? = some r1) :
    ∀ n ∈ appN J R c₁, n ≠ r1 → IsCompleteTo G n Y := by
  intro n1 hn1 hne1
  by_contra hnc
  have hl_ip := rung_ip hR hc
  have hnd := hl_ip.2.1
  obtain ⟨r2, hr2⟩ := last_ex (rung_ne hR hc)
  have hr12 : r1 ≠ r2 := by
    rintro rfl; have := S58F.len_one_of hnd hr1 hr2; omega
  have other1 : ∀ m ∈ appN J R c₁, m ≠ n1 → IsCompleteTo G m Y := by
    intro m hm hmn; by_contra h'; exact hmn (ncard_other hcl1 ⟨hm, h'⟩ ⟨hn1, hnc⟩)
  have hr1N : r1 ∈ appN J R c₁ := headN hR hc hr1
  have hr2N : r2 ∈ appN J R c₂ := lastN hR hc hr2
  have hr1c : IsCompleteTo G r1 Y := other1 r1 hr1N hne1.symm
  have lN1 : ∀ z ∈ R c₁ c₂, z ∈ appN J R c₁ → z = r1 := by
    intro z hz hzN; rw [(memN hR hc hz).mp hzN] at hr1; exact Option.some_inj.mp hr1
  have lN2 : ∀ z ∈ R c₁ c₂, z ∈ appN J R c₂ → z = r2 := by
    intro z hz hzN; rw [(memN' hR hc hz).mp hzN] at hr2; exact Option.some_inj.mp hr2
  have l_int : ∀ z ∈ R c₁ c₂, z ≠ r1 → z ≠ r2 → ¬ IsCompleteTo G z Y := by
    intro z hz h1 h2 hzc
    rcases hX2 z (appVerts_of hR hc hz) hzc with h | h
    · exact h1 (lN1 z hz h)
    · exact h2 (lN2 z hz h)
  have hr2_not1 : r2 ∉ appN J R c₁ := fun h => hr12 (lN1 r2 (mem_of_last hr2) h).symm
  have hr1_not2 : r1 ∉ appN J R c₂ := fun h => hr12 (lN2 r1 (mem_of_head hr1) h)
  obtain ⟨w, hw, -, hwn⟩ := appN_mem hR hn1
  have hw2 : w ≠ c₂ := by rintro rfl; rw [hr1] at hwn; exact hne1 (Option.some_inj.mp hwn).symm
  have cross_l : ∀ z ∈ R c₁ c₂, ∀ q ∈ appVerts J R, q ∉ R c₁ c₂ → G.Adj z q →
      (z ∈ appN J R c₁ ∧ q ∈ appN J R c₁) ∨ (z ∈ appN J R c₂ ∧ q ∈ appN J R c₂) := by
    intro z hz q hq hql hzq
    obtain ⟨a, b, hab, hqab⟩ := hq
    have hne : s(c₁, c₂) ≠ s(a, b) := by
      intro he
      rcases sym2_cases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact hql hqab
      · subst h1; subst h2; exact hql ((mem_rev hR hab).mpr hqab)
    obtain ⟨t, ht1, -, hzt, hqt⟩ := adj_cross hR hc hab hne hz hqab hzq
    rcases ht1 with rfl | rfl
    · exact Or.inl ⟨hzt, hqt⟩
    · exact Or.inr ⟨hzt, hqt⟩
  by_cases hr2c : IsCompleteTo G r2 Y
  · 
    have hp_ex : ∃ p, J.Adj c₂ p ∧ p ≠ c₁ ∧ ∀ v', (R c₂ p).head? = some v' → IsCompleteTo G v' Y := by
      by_cases hall : ∃ m ∈ appN J R c₂, ¬ IsCompleteTo G m Y
      · obtain ⟨m, hm, hmc⟩ := hall
        obtain ⟨x0, hx0, -, hx0m⟩ := appN_mem hR hm
        have hx01 : x0 ≠ c₁ := by
          rintro rfl
          rw [rev hR hc, List.head?_reverse, hr2] at hx0m
          exact hmc (Option.some_inj.mp hx0m ▸ hr2c)
        obtain ⟨p, hp, hp1, hpx⟩ := S58K.three_nbrs hJ c₂ c₁ x0 hc.ne hx0.ne'
        refine ⟨p, hp, hp1, fun v' hv' => ?_⟩
        by_contra hv'c
        exact heads_ne hR hp hx0 hpx hv' hx0m (ncard_other hcl2 ⟨headN hR hp hv', hv'c⟩ ⟨hm, hmc⟩)
      · push Not at hall
        obtain ⟨p, hp, hp1, -⟩ := S58K.three_nbrs hJ c₂ c₁ c₁ hc.ne hc.ne
        exact ⟨p, hp, hp1, fun v' hv' => hall v' (headN hR hp hv')⟩
    obtain ⟨p, hp, hp1, hpc⟩ := hp_ex
    obtain ⟨n2', hn2'⟩ := head_ex hR hp
    have hn2c := hpc n2' hn2'
    obtain ⟨P, hPip, hPh, hPl, hPodd, hPapp, hPl12, hPN1, hPN2⟩ :=
      cross_path hR hJ hc hodd hw hw2 hp hp1 hwn hn2'
    have hr1P : r1 ∉ P := by
      intro h; have := hPN1 r1 h hr1N; rw [hPh] at this
      exact hne1 (Option.some_inj.mp this)
    have hadj : ∀ x ∈ P, G.Adj r1 x ↔ P.head? = some x := by
      intro x hx; constructor
      · intro h
        rcases cross_l r1 (mem_of_head hr1) x (hPapp x hx) (hPl12 x hx) h with ⟨-, h'⟩ | ⟨h', -⟩
        · exact hPN1 x hx h'
        · exact absurd h' hr1_not2
      · intro h; rw [hPh] at h; cases Option.some_inj.mp h
        exact adjN hR hr1N hn1 hne1.symm
    have hQ : IsInducedPath G (r1 :: P) := ip_cons hPip hr1P hadj
    have hQnd := hQ.2.1
    have hQl : (r1 :: P).getLast? = some n2' := by
      rw [List.getLast?_cons, hPl]; rfl
    have hQodd : Odd ((r1 :: P).length - 1) := by simpa using hPodd
    have hQY : ∀ v ∈ r1 :: P, v ∉ Y := by
      intro v hv hvY
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hYapp _ hvY (appVerts_of hR hc (mem_of_head hr1))
      · exact hYapp _ hvY (hPapp v hv)
    have hPint : ∀ k (hk : k < P.length), 0 < k → k + 1 < P.length → ¬ IsCompleteTo G P[k] Y := by
      intro k hk hk0 hk1 hcpl
      rcases hX2 _ (hPapp _ (List.getElem_mem hk)) hcpl with h | h
      · have := hPN1 _ (List.getElem_mem hk) h
        rw [head_iff hPip.2.1 hk] at this; omega
      · have := hPN2 _ (List.getElem_mem hk) h
        rw [last_iff hPip.2.1 hk] at this; omega
    have hP0 : ∀ (hk : 0 < P.length), P[0] = n1 := by
      intro hk; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk] at hPh
      exact Option.some_inj.mp hPh
    have hno : ¬ HasCompleteEdge G Y (r1 :: P) := by
      rintro ⟨i, a, b, ha, hb, hac, hbc⟩
      rcases i with _ | k
      · simp only [List.getElem?_cons_succ, zero_add] at hb
        rw [List.getElem?_eq_some_iff] at hb
        obtain ⟨hk, hb⟩ := hb
        rw [hP0 hk] at hb; subst hb; exact hnc hbc
      · simp only [List.getElem?_cons_succ] at ha hb
        rw [List.getElem?_eq_some_iff] at ha hb
        obtain ⟨hk, ha⟩ := ha
        obtain ⟨hk1, -⟩ := hb
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [hP0 hk] at ha; subst ha; exact hnc hac
        · subst ha; exact hPint k hk hk0 hk1 hac
    obtain ⟨q, hqI, hq⟩ := SPGT.Tools.lemma_2_2 G hG Y hYc (r1 :: P) hQ hQY hQodd r1 n2' rfl hQl
      hr1c hn2c hno r2 hr2c
    rw [interior_iff hQnd] at hqI
    obtain ⟨hqQ, hqh, hql⟩ := hqI
    have hqP : q ∈ P := by
      rcases List.mem_cons.mp hqQ with rfl | h
      · exact absurd rfl hqh
      · exact h
    rcases cross_l r2 (mem_of_last hr2) q (hPapp q hqP) (hPl12 q hqP) hq with ⟨h', -⟩ | ⟨-, h'⟩
    · exact hr2_not1 h'
    · exact hql (by rw [hQl, ← hPl]; exact (hPN2 q hqP h').symm ▸ rfl)
  · 
    obtain ⟨x, hx, hx2, hxw⟩ := S58K.three_nbrs hJ c₁ c₂ w hc.ne' hw.ne'
    obtain ⟨m, hm⟩ := head_ex hR hx
    have hmr1 : m ≠ r1 := heads_ne hR hx hc hx2 hm hr1
    have hmn1 : m ≠ n1 := heads_ne hR hx hw hxw hm hwn
    have hmc := other1 m (headN hR hx hm) hmn1
    obtain ⟨p, hp, hp1, -⟩ := S58K.three_nbrs hJ c₂ c₁ c₁ hc.ne hc.ne
    obtain ⟨n2, hn2⟩ := head_ex hR hp
    have hr2h : (R c₂ c₁).head? = some r2 := by rw [rev hR hc, List.head?_reverse]; exact hr2
    have hn2r2 : n2 ≠ r2 := heads_ne hR hp hc.symm hp1 hn2 hr2h
    have hn2N : n2 ∈ appN J R c₂ := headN hR hp hn2
    have hn2c : IsCompleteTo G n2 Y := by
      by_contra h'
      exact hn2r2 (ncard_other hcl2 ⟨hn2N, h'⟩ ⟨hr2N, hr2c⟩)
    have hn2l : n2 ∉ R c₁ c₂ := fun h => hn2r2 (lN2 n2 h hn2N)
    have hadj : ∀ z ∈ R c₁ c₂, G.Adj z n2 ↔ (R c₁ c₂).getLast? = some z := by
      intro z hz; constructor
      · intro h
        rcases cross_l z hz n2 (appVerts_of hR hp (mem_of_head hn2)) hn2l h with ⟨-, h'⟩ | ⟨h', -⟩
        · obtain ⟨d, hd, hdn⟩ := h'
          rcases sym2_cases (same_edge hR hd hp (mem_of_head hdn) (mem_of_head hn2)) with
            ⟨h1, -⟩ | ⟨h1, h2⟩
          · exact absurd h1 hc.ne
          · exact absurd h1.symm hp1
        · exact (memN' hR hc hz).mp h'
      · intro h; rw [hr2] at h; cases Option.some_inj.mp h
        exact adjN hR hr2N hn2N hn2r2.symm
    have hP : IsInducedPath G (R c₁ c₂ ++ [n2]) := ip_append_single hl_ip hn2l hadj
    have hPnd := hP.2.1
    have hPh : (R c₁ c₂ ++ [n2]).head? = some r1 := by
      rw [List.head?_append_of_ne_nil _ (rung_ne hR hc)]; exact hr1
    have hPl : (R c₁ c₂ ++ [n2]).getLast? = some n2 := by simp
    have hPodd : Odd ((R c₁ c₂ ++ [n2]).length - 1) := by simpa using hodd
    have hPY : ∀ v ∈ R c₁ c₂ ++ [n2], v ∉ Y := by
      intro v hv hvY
      rcases List.mem_append.mp hv with h | h
      · exact hYapp _ hvY (appVerts_of hR hc h)
      · simp at h; subst h; exact hYapp _ hvY (appVerts_of hR hp (mem_of_head hn2))
    have lidx : ∀ k (hk : k < (R c₁ c₂).length), 0 < k → ¬ IsCompleteTo G (R c₁ c₂)[k] Y := by
      intro k hk hk0 hkc
      by_cases hkl : k + 1 = (R c₁ c₂).length
      · have : (R c₁ c₂).getLast? = some (R c₁ c₂)[k] := (last_iff hnd hk).mpr hkl
        rw [hr2] at this; rw [← Option.some_inj.mp this] at hkc; exact hr2c hkc
      · refine l_int _ (List.getElem_mem hk) ?_ ?_ hkc
        · intro h; have := (head_iff hnd hk).mp (h ▸ hr1); omega
        · intro h; have := (last_iff hnd hk).mp (h ▸ hr2); omega
    have hno : ¬ HasCompleteEdge G Y (R c₁ c₂ ++ [n2]) := by
      rintro ⟨i, a, b, ha, hb, hac, hbc⟩
      have hi : i < (R c₁ c₂).length := by
        have := (List.getElem?_eq_some_iff.mp hb).1; simp at this; omega
      rw [List.getElem?_append_left hi, List.getElem?_eq_some_iff] at ha
      obtain ⟨_, ha⟩ := ha
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [List.getElem?_append_left (by omega), List.getElem?_eq_some_iff] at hb
        obtain ⟨_, hb⟩ := hb
        exact lidx 1 (by omega) (by omega) (by rw [← hb] at hbc; exact hbc)
      · exact lidx i hi hi0 (by rw [← ha] at hac; exact hac)
    obtain ⟨q, hqI, hq⟩ := SPGT.Tools.lemma_2_2 G hG Y hYc _ hP hPY hPodd r1 n2 hPh hPl hr1c hn2c
      hno m hmc
    rw [interior_iff hPnd] at hqI
    obtain ⟨hqP, hqh, hql⟩ := hqI
    have hql' : q ∈ R c₁ c₂ := by
      rcases List.mem_append.mp hqP with h | h
      · exact h
      · simp at h; subst h; exact absurd hPl hql
    have hqm : G.Adj q m := hq.symm
    rcases cross_l q hql' m (appVerts_of hR hx (mem_of_head hm))
        (fun h => hmr1 (lN1 m h (headN hR hx hm))) hqm with ⟨h', -⟩ | ⟨-, h'⟩
    · exact hqh (by rw [hPh, lN1 q hql' h'])
    · obtain ⟨d, hd, hdm⟩ := h'
      rcases sym2_cases (same_edge hR hd hx (mem_of_head hdm) (mem_of_head hm)) with
        ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hc.ne h1.symm
      · exact hx2 h1.symm
end claim3
end S58K
end
section
open StrongPerfectGraph.Main SPGT SPGT.S58 SPGT.S58I
namespace S58K
variable {W V : Type*}
theorem ip3 (H : SimpleGraph V) {a b c : V} (hab : H.Adj a b) (hbc : H.Adj b c) (hac : ¬ H.Adj a c)
    (nac : a ≠ c) : IsInducedPath H [a, b, c] := by
  have nab := hab.ne; have nbc := hbc.ne
  have hca : ¬ H.Adj c a := fun h => hac h.symm
  refine ⟨by simp, by simp [nab, nac, nbc], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hab, hbc, hab.symm, hbc.symm, hac, hca]
theorem ip4 (H : SimpleGraph V) {a b c d : V} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d)
    (hac : ¬ H.Adj a c) (had : ¬ H.Adj a d) (hbd : ¬ H.Adj b d) (nac : a ≠ c) (nad : a ≠ d)
    (nbd : b ≠ d) : IsInducedPath H [a, b, c, d] := by
  have nab := hab.ne; have nbc := hbc.ne; have ncd := hcd.ne
  have hca : ¬ H.Adj c a := fun h => hac h.symm
  have hda : ¬ H.Adj d a := fun h => had h.symm
  have hdb : ¬ H.Adj d b := fun h => hbd h.symm
  refine ⟨by simp, by simp [nab, nac, nad, nbc, nbd, ncd], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hab, hbc, hcd, hab.symm, hbc.symm, hcd.symm, hac, had, hbd, hca, hda, hdb]
theorem ip5 (H : SimpleGraph V) {a b c d e : V} (hab : H.Adj a b) (hbc : H.Adj b c)
    (hcd : H.Adj c d) (hde : H.Adj d e)
    (hac : ¬ H.Adj a c) (had : ¬ H.Adj a d) (hae : ¬ H.Adj a e) (hbd : ¬ H.Adj b d)
    (hbe : ¬ H.Adj b e) (hce : ¬ H.Adj c e)
    (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (nbd : b ≠ d) (nbe : b ≠ e) (nce : c ≠ e) :
    IsInducedPath H [a, b, c, d, e] := by
  have nab := hab.ne; have nbc := hbc.ne; have ncd := hcd.ne; have nde := hde.ne
  have hca : ¬ H.Adj c a := fun h => hac h.symm
  have hda : ¬ H.Adj d a := fun h => had h.symm
  have hea : ¬ H.Adj e a := fun h => hae h.symm
  have hdb : ¬ H.Adj d b := fun h => hbd h.symm
  have heb : ¬ H.Adj e b := fun h => hbe h.symm
  have hec : ¬ H.Adj e c := fun h => hce h.symm
  refine ⟨by simp, by simp [nab, nac, nad, nae, nbc, nbd, nbe, ncd, nce, nde], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hab, hbc, hcd, hde, hab.symm, hbc.symm, hcd.symm, hde.symm, hac, had, hae, hbd, hbe, hce,
      hca, hda, hea, hdb, heb, hec]
theorem interior_sub {l : List V} {S : Set V} (hnd : l.Nodup)
    (h : ∀ v ∈ l, l.head? ≠ some v → l.getLast? ≠ some v → v ∈ S) : Interior l ⊆ S := by
  intro v hv; rw [interior_iff hnd] at hv; exact h v hv.1 hv.2.1 hv.2.2
theorem exists_third [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J) (a b : W) :
    ∃ w, w ≠ a ∧ w ≠ b := by
  by_contra hno
  push Not at hno
  have hsub : (Finset.univ : Finset W) ⊆ {a, b} := by
    intro w _
    by_cases h1 : w = a
    · simp [h1]
    · simp [hno w h1]
  have := Finset.card_le_card hsub
  have h3 : ({a, b} : Finset W).card ≤ 2 := Finset.card_le_two
  have h4 := hJ.1
  rw [Finset.card_univ] at this
  omega
theorem appN_app {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
    (hR : IsAppearance J G R) {c : W} {x : V} (h : x ∈ appN J R c) : x ∈ appVerts J R := by
  obtain ⟨d, hd, hh⟩ := h
  exact appVerts_of hR hd (mem_of_head hh)
theorem cA {G : SimpleGraph V} {x y : V} (hne : x ≠ y) (h : ¬ G.Adj x y) : Gᶜ.Adj x y :=
  (SimpleGraph.compl_adj G x y).mpr ⟨hne, h⟩
theorem ncA {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : ¬ Gᶜ.Adj x y :=
  fun h' => ((SimpleGraph.compl_adj G x y).mp h').2 h
end S58K
end
section
open StrongPerfectGraph.Main SPGT SPGT.S58 SPGT.S58I
namespace S58K
theorem main {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (Y : Set V) (hYne : Y.Nonempty) (R : W → W → List V) (hR : IsAppearance J G R)
    (c₁ c₂ : W) (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length)
    (hY : IsMaxDomSet J G R c₁ c₂ Y)
    (hsep : ∀ F : Set V, IsConnectedSet G F → (∀ f ∈ F, f ∉ sepSet J G R c₁ c₂ Y) →
      (∃ f ∈ F, ∃ s ∈ sideS J G R c₁ c₂ Y, G.Adj f s) →
      ¬ ∃ f ∈ F, ∃ t ∈ sideT J G R c₁ c₂ Y, G.Adj f t) :
    AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨sep, hsepdef⟩ : ∃ S : Set V, S = sepSet J G R c₁ c₂ Y := ⟨_, rfl⟩
  have sep_iff : ∀ v, v ∈ sep ↔ v ∈ Y ∨ (IsCompleteTo G v Y ∧
      (v ∉ appVerts J R ∨ v ∈ appN J R c₁ ∨ v ∈ appN J R c₂)) := by
    intro v; rw [hsepdef]; rfl
  have h2 : 2 ≤ (R c₁ c₂).length := by omega
  have hYapp : ∀ y ∈ Y, y ∉ appVerts J R :=
    fun y hy hya => not_dom_app hR hJ hc h2 hya (hY.2.1 y hy)
  obtain ⟨hcl1, hcl2⟩ := SPGT.S58.crst_7_5_claim1 G hG J hJ R hR c₁ c₂ hc hodd h3 Y hY.1 hY.2.1
  have hl_ip := rung_ip hR hc
  have hnd := hl_ip.2.1
  obtain ⟨r1, hr1⟩ := head_ex hR hc
  obtain ⟨r2, hr2⟩ := last_ex (rung_ne hR hc)
  have hr12 : r1 ≠ r2 := by
    rintro rfl; have := S58F.len_one_of hnd hr1 hr2; omega
  have hr2h : (R c₂ c₁).head? = some r2 := by rw [rev hR hc, List.head?_reverse]; exact hr2
  have lN1 : ∀ z ∈ R c₁ c₂, z ∈ appN J R c₁ → z = r1 := by
    intro z hz hzN; rw [(memN hR hc hz).mp hzN] at hr1; exact Option.some_inj.mp hr1
  have lN2 : ∀ z ∈ R c₁ c₂, z ∈ appN J R c₂ → z = r2 := by
    intro z hz hzN; rw [(memN' hR hc hz).mp hzN] at hr2; exact Option.some_inj.mp hr2
  have hA_app : ∀ v ∈ appVerts J R, v ∉ appN J R c₁ → v ∉ appN J R c₂ → v ∉ sep := by
    intro v hv h1 h2' hs
    rcases (sep_iff v).mp hs with hs | ⟨-, hs⟩
    · exact hYapp v hs hv
    · rcases hs with hs | hs | hs
      · exact hs hv
      · exact h1 hs
      · exact h2' hs
  have hBY : ∀ v ∈ sep, v ∉ Y → IsCompleteTo G v Y := by
    intro v hv hvY
    rcases (sep_iff v).mp hv with hv | hv
    · exact absurd hv hvY
    · exact hv.1
  have hYsub : Y ⊆ sep := fun y hy => (sep_iff y).mpr (Or.inl hy)
  have hs0l : 1 < (R c₁ c₂).length := by omega
  obtain ⟨s0, hs0def⟩ : ∃ s, s = (R c₁ c₂)[1] := ⟨_, rfl⟩
  have hs0mem : s0 ∈ R c₁ c₂ := hs0def ▸ List.getElem_mem hs0l
  have hs0r1 : s0 ≠ r1 := by
    intro h; rw [h] at hs0def; rw [hs0def] at hr1
    have := (head_iff hnd hs0l).mp hr1; omega
  have hs0r2 : s0 ≠ r2 := by
    intro h; rw [h] at hs0def; rw [hs0def] at hr2
    have := (last_iff hnd hs0l).mp hr2; omega
  have hs0A : s0 ∉ sep := hA_app s0 (appVerts_of hR hc hs0mem)
    (fun h => hs0r1 (lN1 _ hs0mem h)) (fun h => hs0r2 (lN2 _ hs0mem h))
  have hs0S : s0 ∈ sideS J G R c₁ c₂ Y := ⟨hs0mem, hsepdef ▸ hs0A⟩
  obtain ⟨w0, hw01, hw02⟩ := exists_third hJ c₁ c₂
  obtain ⟨x0, hx0, hx01, hx02⟩ := three_nbrs hJ w0 c₁ c₂ hw01.symm hw02.symm
  obtain ⟨t0, ht0⟩ := head_ex hR hx0
  have ht0mem : t0 ∈ R w0 x0 := mem_of_head ht0
  have ht0l : t0 ∉ R c₁ c₂ := by
    intro h
    rcases sym2_cases (same_edge hR hx0 hc ht0mem h) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hw01 h1
    · exact hw02 h1
  have ht0A : t0 ∉ sep := by
    refine hA_app t0 (appVerts_of hR hx0 ht0mem) ?_ ?_
    · intro h
      rcases appN_end hR hx0 ht0mem h with h' | h'
      · exact hw01 h'.symm
      · exact hx01 h'.symm
    · intro h
      rcases appN_end hR hx0 ht0mem h with h' | h'
      · exact hw02 h'.symm
      · exact hx02 h'.symm
  have ht0T : t0 ∈ sideT J G R c₁ c₂ Y := ⟨appVerts_of hR hx0 ht0mem, ht0l, hsepdef ▸ ht0A⟩
  have hs0t0 : s0 ≠ t0 := by rintro rfl; exact ht0l hs0mem
  have hAconn : ¬ IsConnectedSet G sepᶜ := by
    intro hconn
    obtain ⟨f, hf, hadj⟩ := conn_nbr hconn hs0A ht0A hs0t0
    obtain ⟨f', hf', hadj'⟩ := conn_nbr hconn ht0A hs0A hs0t0.symm
    exact hsep sepᶜ hconn (fun f hf => hsepdef ▸ hf) ⟨f, hf, s0, hs0S, hadj.symm⟩
      ⟨f', hf', t0, ht0T, hadj'.symm⟩
  have hYcomp : IsComponentOf Gᶜ sep Y := by
    refine ⟨hYne, hYsub, hY.1, ?_⟩
    intro D hYD hDs hD z hz
    obtain ⟨y0, hy0⟩ := hYne
    exact reach_in_Y hBY (hDs (hYD hy0)) (hDs hz) hy0 (S58F.conn_reach hD hDs (hYD hy0) hz)
  obtain ⟨xa, hxa, hxa2, -⟩ := three_nbrs hJ c₁ c₂ c₂ hc.ne' hc.ne'
  obtain ⟨ma, hma⟩ := head_ex hR hxa
  have hmar1 : ma ≠ r1 := heads_ne hR hxa hc hxa2 hma hr1
  have hmaN : ma ∈ appN J R c₁ := headN hR hxa hma
  obtain ⟨pb, hpb, hpb1, -⟩ := three_nbrs hJ c₂ c₁ c₁ hc.ne hc.ne
  obtain ⟨mb, hmb⟩ := head_ex hR hpb
  have hmbr2 : mb ≠ r2 := heads_ne hR hpb hc.symm hpb1 hmb hr2h
  have hmbN : mb ∈ appN J R c₂ := headN hR hpb hmb
  have hexc : ∃ v ∈ appN J R c₁, IsCompleteTo G v Y := by
    by_contra hno
    have hno' : ∀ v ∈ appN J R c₁, ¬ IsCompleteTo G v Y := fun v hv h => hno ⟨v, hv, h⟩
    exact hmar1 (ncard_other hcl1 ⟨hmaN, hno' _ hmaN⟩
      ⟨headN hR hc hr1, hno' _ (headN hR hc hr1)⟩)
  obtain ⟨vc, hvcN, hvcc⟩ := hexc
  have hvcB : vc ∈ sep := (sep_iff vc).mpr (Or.inr ⟨hvcc, Or.inr (Or.inl hvcN)⟩)
  have hvcY : vc ∉ Y := fun h => hYapp vc h (appN_app hR hvcN)
  have hBconn : ¬ IsConnectedSet Gᶜ sep := by
    intro hconn
    obtain ⟨y0, hy0⟩ := hYne
    exact hvcY (reach_in_Y hBY (hYsub hy0) hvcB hy0 (hconn y0 (hYsub hy0) vc hvcB))
  have hskew : IsSkewPartition G sepᶜ sep :=
    ⟨disjoint_compl_left, Set.compl_union_self sep, hAconn, hBconn⟩
  by_contra hno
  have hX2 : ∀ v ∈ appVerts J R, IsCompleteTo G v Y → v ∈ appN J R c₁ ∨ v ∈ appN J R c₂ := by
    intro v hv hvc
    by_contra hn
    rw [not_or] at hn
    exact hno (SPGT.Tools.lemma_4_2 G hG sepᶜ sep hskew
      (Or.inr ⟨v, hA_app v hv hn.1 hn.2, Y, hYcomp, hvc⟩))
  have comp1 := claim3_side hG hR hJ hc hodd h3 Y hY.1 hYapp hcl1 hcl2 hX2 hr1
  have hrev : R c₂ c₁ = (R c₁ c₂).reverse := rev hR hc
  have comp2 := claim3_side hG hR hJ hc.symm (by rw [hrev, List.length_reverse]; exact hodd)
    (by rw [hrev, List.length_reverse]; exact h3) Y hY.1 hYapp hcl2 hcl1
    (fun v hv hvc => (hX2 v hv hvc).symm) hr2h
  have hN12 : ∀ z, z ∈ appN J R c₁ → z ∈ appN J R c₂ → False := by
    intro z h1 h2'
    obtain ⟨d, hd, hdz⟩ := h1
    rcases appN_end hR hd (mem_of_head hdz) h2' with h | h
    · exact hc.ne h.symm
    · rw [← h] at hdz
      have e1 : z = r1 := Option.some_inj.mp (hdz.symm.trans hr1)
      exact hr12 (e1.symm.trans (lN2 z (mem_of_head hdz) h2'))
  have gc : ∀ a b, a ∈ appN J R c₁ → b ∈ appN J R c₂ → Gᶜ.Adj a b := by
    intro a b ha hb
    refine cA ?_ (noN12 hR hc hodd h3 ha hb)
    rintro rfl; exact hN12 a ha hb
  obtain ⟨Wk, hWkdef⟩ : ∃ S : Set V,
      S = {v | (v ∈ appN J R c₁ ∧ v ≠ r1) ∨ (v ∈ appN J R c₂ ∧ v ≠ r2)} := ⟨_, rfl⟩
  have mW : ∀ v, v ∈ Wk ↔ (v ∈ appN J R c₁ ∧ v ≠ r1) ∨ (v ∈ appN J R c₂ ∧ v ≠ r2) := by
    intro v; rw [hWkdef]; rfl
  have hWB : Wk ⊆ sep := by
    intro v hv
    rcases (mW v).mp hv with hv | hv
    · exact (sep_iff v).mpr (Or.inr ⟨comp1 v hv.1 hv.2, Or.inr (Or.inl hv.1)⟩)
    · exact (sep_iff v).mpr (Or.inr ⟨comp2 v hv.1 hv.2, Or.inr (Or.inr hv.1)⟩)
  have hmaW : ma ∈ Wk := (mW ma).mpr (Or.inl ⟨hmaN, hmar1⟩)
  have hmbW : mb ∈ Wk := (mW mb).mpr (Or.inr ⟨hmbN, hmbr2⟩)
  have hWconn : IsConnectedSet Gᶜ Wk := by
    have key : ∀ x (hx : x ∈ Wk), (Gᶜ.induce Wk).Reachable ⟨mb, hmbW⟩ ⟨x, hx⟩ := by
      intro x hx
      have e12 : (Gᶜ.induce Wk).Reachable ⟨mb, hmbW⟩ ⟨ma, hmaW⟩ :=
        S58F.c_reach_of_adj (G := Gᶜ) hmbW hmaW (gc ma mb hmaN hmbN).symm
      rcases (mW x).mp hx with ⟨hx1, -⟩ | ⟨hx2, -⟩
      · exact S58F.c_reach_of_adj (G := Gᶜ) hmbW hx (gc x mb hx1 hmbN).symm
      · exact e12.trans (S58F.c_reach_of_adj (G := Gᶜ) hmaW hx (gc ma x hmaN hx2))
    intro u hu v hv
    exact (key u hu).symm.trans (key v hv)
  have hnoWc : ∀ c ∈ sepᶜ, ¬ IsCompleteTo G c Wk := by
    intro c hcA hcW
    have hcY : c ∉ Y := fun h => hcA (hYsub h)
    have hnotY : ¬ IsCompleteTo G c Y := by
      intro hcc
      apply hcA
      apply (sep_iff c).mpr
      refine Or.inr ⟨hcc, ?_⟩
      by_cases hca : c ∈ appVerts J R
      · exact Or.inr (hX2 c hca hcc)
      · exact Or.inl hca
    obtain ⟨y, hy, hcy⟩ : ∃ y ∈ Y, ¬ G.Adj c y := by
      by_contra h
      exact hnotY (fun y hy => by by_contra h'; exact h ⟨y, hy, h'⟩)
    have hcy' : Gᶜ.Adj c y := cA (by rintro rfl; exact hcY hy) hcy
    have hconn' := S58F.conn_insert (G := Gᶜ) hY.1 hy hcy'
    have hdom : IsDominant J G R c₁ c₂ c := by
      constructor
      · rw [Set.ncard_le_one_iff (Set.toFinite _)]
        intro a b ha hb
        have key : ∀ z, z ∈ appN J R c₁ → ¬ G.Adj c z → z = r1 := fun z hz hn => by
          by_contra hne; exact hn (hcW z ((mW z).mpr (Or.inl ⟨hz, hne⟩)))
        exact (key a ha.1 ha.2).trans (key b hb.1 hb.2).symm
      · rw [Set.ncard_le_one_iff (Set.toFinite _)]
        intro a b ha hb
        have key : ∀ z, z ∈ appN J R c₂ → ¬ G.Adj c z → z = r2 := fun z hz hn => by
          by_contra hne; exact hn (hcW z ((mW z).mpr (Or.inr ⟨hz, hne⟩)))
        exact (key a ha.1 ha.2).trans (key b hb.1 hb.2).symm
    have hsub := hY.2.2 (insert c Y) (Set.subset_insert c Y) hconn' (by
      intro z hz
      rcases hz with rfl | hz
      · exact hdom
      · exact hY.2.1 z hz)
    exact hcY (hsub (Set.mem_insert c Y))
  have pathW : ∀ u ∈ Wk, ∀ v ∈ Wk, ¬ G.Adj u v → u ≠ v →
      ∃ P, IsPathVia G P u v sepᶜ ∧ Even (P.length - 1) := by
    have one : ∀ u v, u ∈ appN J R c₁ → u ≠ r1 → v ∈ appN J R c₂ → v ≠ r2 →
        ∃ P, IsPathVia G P u v sepᶜ ∧ Even (P.length - 1) := by
      intro u v hu hur hv hvr
      obtain ⟨w, hw, -, hwu⟩ := appN_mem hR hu
      have hw2 : w ≠ c₂ := by
        rintro rfl; exact hur (Option.some_inj.mp (hwu.symm.trans hr1))
      obtain ⟨p, hp, -, hpv⟩ := appN_mem hR hv
      have hp1 : p ≠ c₁ := by
        rintro rfl; exact hvr (Option.some_inj.mp (hpv.symm.trans hr2h))
      obtain ⟨P, hPip, hPh, hPl, hPodd, hPapp, -, hPN1, hPN2⟩ :=
        cross_path hR hJ hc hodd hw hw2 hp hp1 hwu hpv
      refine ⟨P, ⟨hPip, hPh, hPl, ?_⟩, ?_⟩
      · apply interior_sub hPip.2.1
        intro z hz hzh hzl
        exact hA_app z (hPapp z hz) (fun h => hzh (hPN1 z hz h)) (fun h => hzl (hPN2 z hz h))
      · obtain ⟨k, hk⟩ := hPodd; exact ⟨k, by omega⟩
    intro u hu v hv hnadj hne
    rcases (mW u).mp hu with ⟨hu1, hur⟩ | ⟨hu2, hur⟩ <;>
      rcases (mW v).mp hv with ⟨hv1, hvr⟩ | ⟨hv2, hvr⟩
    · exact absurd (adjN hR hu1 hv1 hne) hnadj
    · exact one u v hu1 hur hv2 hvr
    · obtain ⟨P, ⟨hPip, hPh, hPl, hPi⟩, hPe⟩ := one v u hv1 hvr hu2 hur
      refine ⟨P.reverse, ⟨ip_reverse hPip, ?_, ?_, ?_⟩, ?_⟩
      · rw [List.head?_reverse]; exact hPl
      · rw [List.getLast?_reverse]; exact hPh
      · rw [interior_reverse hPip.2.1]; exact hPi
      · rw [List.length_reverse]; exact hPe
    · exact absurd (adjN hR hu2 hv2 hne) hnadj
  have neB : ∀ x ∈ sepᶜ, ∀ y ∈ Wk, x ≠ y := by
    rintro x hx y hy rfl; exact hx (hWB hy)
  have diff_false : ∀ u ∈ sepᶜ, ∀ v ∈ sepᶜ, G.Adj u v → ∀ a ∈ Wk, ∀ c ∈ Wk, ¬ G.Adj a c →
      a ≠ c → ¬ G.Adj u a → G.Adj v a → G.Adj u c → ¬ G.Adj v c → False := by
    intro u hu v hv huv a ha c hc' hac hac' hua hva huc hvc
    obtain ⟨P, hP, hPe⟩ := pathW a ha c hc' hac hac'
    have nau : a ≠ u := (neB u hu a ha).symm
    have nvc : v ≠ c := neB v hv c hc'
    have hQ : IsInducedPath G [a, v, u, c] :=
      ip4 G hva.symm huv.symm huc (fun h => hua h.symm) hac hvc nau hac' nvc
    refine hno (SPGT.Tools.lemma_4_3 G hG sepᶜ sep hskew
      (Or.inl ⟨a, hWB ha, c, hWB hc', [a, v, u, c], P, ⟨hQ, rfl, rfl, ?_⟩, hP, ⟨1, rfl⟩, hPe⟩)).2
    apply interior_sub hQ.2.1
    intro z hz hzh hzl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact absurd rfl hzh
    · exact hv
    · exact hu
    · exact absurd (by simp) hzl
  have other_side : ∀ a ∈ Wk, ∀ c ∈ Wk, G.Adj a c →
      ∃ b ∈ Wk, ¬ G.Adj a b ∧ ¬ G.Adj c b ∧ a ≠ b ∧ c ≠ b := by
    intro a ha c hc' hac
    rcases (mW a).mp ha with ⟨ha1, -⟩ | ⟨ha2, -⟩
    · have hc1 : c ∈ appN J R c₁ := by
        rcases (mW c).mp hc' with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd hac (noN12 hR hc hodd h3 ha1 h)
      have g1 := gc a mb ha1 hmbN
      have g2 := gc c mb hc1 hmbN
      exact ⟨mb, hmbW, ((SimpleGraph.compl_adj G a mb).mp g1).2,
        ((SimpleGraph.compl_adj G c mb).mp g2).2, ((SimpleGraph.compl_adj G a mb).mp g1).1,
        ((SimpleGraph.compl_adj G c mb).mp g2).1⟩
    · have hc2 : c ∈ appN J R c₂ := by
        rcases (mW c).mp hc' with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd hac.symm (noN12 hR hc hodd h3 h ha2)
        · exact h
      have g1 := (gc ma a hmaN ha2).symm
      have g2 := (gc ma c hmaN hc2).symm
      exact ⟨ma, hmaW, ((SimpleGraph.compl_adj G a ma).mp g1).2,
        ((SimpleGraph.compl_adj G c ma).mp g2).2, ((SimpleGraph.compl_adj G a ma).mp g1).1,
        ((SimpleGraph.compl_adj G c ma).mp g2).1⟩
  have hq : ∀ u ∈ sepᶜ, ∀ v ∈ sepᶜ, G.Adj u v → (∃ w ∈ Wk, ¬ G.Adj u w) →
      (∃ w ∈ Wk, ¬ G.Adj v w) → ∃ Q, IsPathVia Gᶜ Q u v sep ∧ Even (Q.length - 1) := by
    rintro u hu v hv huv ⟨a, ha, hua⟩ ⟨c, hc', hvc⟩
    by_cases hcase : ∃ w ∈ Wk, ¬ G.Adj u w ∧ ¬ G.Adj v w
    · obtain ⟨w, hw, h1, h2⟩ := hcase
      have hQ : IsInducedPath Gᶜ [u, w, v] :=
        ip3 Gᶜ (cA (neB u hu w hw) h1) (cA (neB v hv w hw).symm (fun h => h2 h.symm)) (ncA huv)
          huv.ne
      refine ⟨[u, w, v], ⟨hQ, rfl, rfl, ?_⟩, ⟨1, rfl⟩⟩
      apply interior_sub hQ.2.1
      intro z hz hzh hzl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact absurd rfl hzh
      · exact hWB hw
      · exact absurd (by simp) hzl
    · have hcase' : ∀ w ∈ Wk, ¬ G.Adj u w → G.Adj v w := fun w hw h1 => by
        by_contra h2; exact hcase ⟨w, hw, h1, h2⟩
      have hva : G.Adj v a := hcase' a ha hua
      have huc : G.Adj u c := by by_contra h; exact hvc (hcase' c hc' h)
      have hac' : a ≠ c := by rintro rfl; exact hua huc
      by_cases hac : G.Adj a c
      · obtain ⟨b, hb, hab, hcb, hab', hcb'⟩ := other_side a ha c hc' hac
        by_cases hub : G.Adj u b
        · by_cases hvb : G.Adj v b
          · have nua := neB u hu a ha
            have nub := neB u hu b hb
            have nuc := neB u hu c hc'
            have nva := neB v hv a ha
            have nvb := neB v hv b hb
            have nvc := neB v hv c hc'
            have hQ : IsInducedPath Gᶜ [u, a, b, c, v] :=
              ip5 Gᶜ (cA nua hua) (cA hab' hab) (cA hcb'.symm (fun h => hcb h.symm))
                (cA nvc.symm (fun h => hvc h.symm)) (ncA hub) (ncA huc) (ncA huv) (ncA hac)
                (ncA hva.symm) (ncA hvb.symm) nub nuc huv.ne hac' nva.symm nvb.symm
            refine ⟨[u, a, b, c, v], ⟨hQ, rfl, rfl, ?_⟩, ⟨2, rfl⟩⟩
            apply interior_sub hQ.2.1
            intro z hz hzh hzl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hzh
            · exact hWB ha
            · exact hWB hb
            · exact hWB hc'
            · exact absurd (by simp) hzl
          · exact (diff_false u hu v hv huv a ha b hb hab hab' hua hva hub hvb).elim
        · exact (diff_false u hu v hv huv b hb c hc' (fun h => hcb h.symm) (Ne.symm hcb') hub
            (hcase' b hb hub) huc hvc).elim
      · exact (diff_false u hu v hv huv a ha c hc' hac hac' hua hva huc hvc).elim
  exact hno (SPGT.Tools.lemma_4_6 G hG sepᶜ sep hskew Wk hWB hWconn
    ⟨S58F.RSet G sepᶜ s0, S58F.rset_comp hs0A, fun c hc' => hnoWc c (S58F.rset_sub hc')⟩
    (S58F.RSet G sepᶜ s0) (S58F.rset_comp hs0A)
    (fun u hu v hv h1 h2 _ _ => pathW u hu v hv h1 h2)
    (fun u hu v hv huv h1 h2 => hq u (S58F.rset_sub hu) v (S58F.rset_sub hv) huv h1 h2))
end S58K
end
open StrongPerfectGraph.Main SPGT SPGT.S58
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (Y : Set V) (hYne : Y.Nonempty) (R : W → W → List V) (hR : IsAppearance J G R)
    (c₁ c₂ : W) (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length)
    (hY : IsMaxDomSet J G R c₁ c₂ Y)
    (hsep : ∀ F : Set V, IsConnectedSet G F → (∀ f ∈ F, f ∉ sepSet J G R c₁ c₂ Y) →
      (∃ f ∈ F, ∃ s ∈ sideS J G R c₁ c₂ Y, G.Adj f s) →
      ¬ ∃ f ∈ F, ∃ t ∈ sideT J G R c₁ c₂ Y, G.Adj f t) :
    AdmitsBalancedSkewPartition G :=
  S58K.main G hG J hJ Y hYne R hR c₁ c₂ hc hodd h3 hY hsep
