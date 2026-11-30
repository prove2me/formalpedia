-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_even_claim9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:32:47.74825+00:00
-- url     : https://prove2.me/submissions/0b3f3121-7eb6-4491-9647-592451512741

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Theorems.hex_48.hex_a8.Thm_SPGT_Tools_lemma_2_2
import Theorems.hex_23.hex_88.Thm_SPGT_S58_lemma_6_1_even_claim8
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S61e2L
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
section core
theorem core_comb (m : ℕ) (hm : Even m) (hm4 : 4 ≤ m) (A : ℕ → Prop)
    (hI : ∃ j, 1 ≤ j ∧ j + 2 ≤ m ∧ A j)
    (hB : ∀ j, A j → j < m)
    (hC : ∀ i j k, A i → A j → A k → i + 2 ≤ j → j + 2 ≤ k → False)
    (hC' : ∀ j, A j → 1 ≤ j → j + 2 ≤ m → A (j - 1) ∨ A (j + 1))
    (hD : ∀ j, A j → A (j + 1) → A (j + 2) → False)
    (hL : ∀ a, A a → (∀ l < a, ¬ A l) → 1 ≤ a → a + 3 ≤ m → Odd a)
    (hR : ∀ b, A b → (∀ l, b < l → ¬ A l) → 2 ≤ b → b + 2 ≤ m → Even b)
    (hH : ∀ j k, A j → A k → j + 2 ≤ k → (∀ l, j < l → l < k → ¬ A l) → Even (k - j))
    (hHd : ∀ a, A a → A (a + 1) → 1 ≤ a → a + 3 ≤ m → Odd a → False) :
    (A 0 ∧ A 1) ∨ (A (m - 2) ∧ A (m - 1)) := by
  classical
  by_contra hng
  have n1 : A 0 → ¬ A 1 := fun h0 h1 => hng (Or.inl ⟨h0, h1⟩)
  have n2 : A (m - 2) → ¬ A (m - 1) := fun h0 h1 => hng (Or.inr ⟨h0, h1⟩)
  obtain ⟨k, hk⟩ := hm
  by_cases h0 : A 0 <;> by_cases hl : A (m - 1)
  · obtain ⟨j, hj1, hj2, hj⟩ := hI
    have h1 := n1 h0
    have h2 : ¬ A (m - 2) := fun h => n2 h hl
    have e1 : j ≠ 1 := by intro he; rw [he] at hj; exact h1 hj
    have e2 : j ≠ m - 2 := by intro he; rw [he] at hj; exact h2 hj
    exact hC 0 j (m - 1) h0 hj hl (by omega) (by omega)
  · have h1 := n1 h0
    obtain ⟨j0, hj01, hj02, hj0⟩ := hI
    have hex : ∃ l, 1 ≤ l ∧ A l := ⟨j0, hj01, hj0⟩
    have hs : 1 ≤ Nat.find hex ∧ A (Nat.find hex) := Nat.find_spec hex
    have hsmin : ∀ l < Nat.find hex, ¬ (1 ≤ l ∧ A l) := fun l hl => Nat.find_min hex hl
    generalize Nat.find hex = s at hs hsmin
    have hs2 : 2 ≤ s := by
      by_contra hc
      have : s = 1 := by omega
      rw [this] at hs; exact h1 hs.2
    have hsm := hB s hs.2
    have hsm' : s ≠ m - 1 := by intro he; rw [he] at hs; exact hl hs.2
    have hEs : Even (s - 0) :=
      hH 0 s h0 hs.2 (by omega) (fun l hl1 hl2 hA => hsmin l hl2 ⟨by omega, hA⟩)
    have hs1 : A (s + 1) := by
      rcases hC' s hs.2 (by omega) (by omega) with h | h
      · exact absurd ⟨by omega, h⟩ (hsmin (s - 1) (by omega))
      · exact h
    have hs1m := hB _ hs1
    have hs1m' : s + 1 ≠ m - 1 := by intro he; rw [he] at hs1; exact hl hs1
    have hE := hR (s + 1) hs1 (fun l hl1 hA => by
      by_cases hl2 : l = s + 2
      · rw [hl2] at hA; exact hD s hs.2 hs1 hA
      · exact hC 0 s l h0 hs.2 hA (by omega) (by omega)) (by omega) (by omega)
    obtain ⟨r1, hr1⟩ := hEs
    obtain ⟨r2, hr2⟩ := hE
    omega
  · have h2 : ¬ A (m - 2) := fun h => n2 h hl
    obtain ⟨j0, hj01, hj02, hj0⟩ := hI
    have hex : ∃ l, A l := ⟨j0, hj0⟩
    have ha : A (Nat.find hex) := Nat.find_spec hex
    have hamin : ∀ l < Nat.find hex, ¬ A l := fun l hl => Nat.find_min hex hl
    have haj : Nat.find hex ≤ j0 := Nat.find_min' hex hj0
    generalize Nat.find hex = a at ha hamin haj
    have ha1 : 1 ≤ a := by
      by_contra hc
      have : a = 0 := by omega
      rw [this] at ha; exact h0 ha
    have ham' : a ≠ m - 2 := by intro he; rw [he] at ha; exact h2 ha
    have hOa := hL a ha hamin ha1 (by omega)
    have hb : A (a + 1) := by
      rcases hC' a ha ha1 (by omega) with h | h
      · exact absurd h (hamin (a - 1) (by omega))
      · exact h
    have hbm' : a + 1 ≠ m - 2 := by intro he; rw [he] at hb; exact h2 hb
    have hE := hH (a + 1) (m - 1) hb hl (by omega) (fun l hl1 hl2 hA => by
      by_cases e1 : l = a + 2
      · rw [e1] at hA; exact hD a ha hb hA
      · by_cases e2 : l = m - 2
        · rw [e2] at hA; exact h2 hA
        · exact hC a l (m - 1) ha hA hl (by omega) (by omega))
    obtain ⟨r1, hr1⟩ := hOa
    obtain ⟨r2, hr2⟩ := hE
    omega
  · obtain ⟨j0, hj01, hj02, hj0⟩ := hI
    have hex : ∃ l, A l := ⟨j0, hj0⟩
    have ha : A (Nat.find hex) := Nat.find_spec hex
    have hamin : ∀ l < Nat.find hex, ¬ A l := fun l hl => Nat.find_min hex hl
    have haj : Nat.find hex ≤ j0 := Nat.find_min' hex hj0
    generalize Nat.find hex = a at ha hamin haj
    have ha1 : 1 ≤ a := by
      by_contra hc
      have : a = 0 := by omega
      rw [this] at ha; exact h0 ha
    have hb : A (a + 1) := by
      rcases hC' a ha ha1 (by omega) with h | h
      · exact absurd h (hamin (a - 1) (by omega))
      · exact h
    have hbm := hB _ hb
    have hbm' : a + 1 ≠ m - 1 := by intro he; rw [he] at hb; exact hl hb
    have hOa := hL a ha hamin ha1 (by omega)
    by_cases hc : ∃ l, a + 2 ≤ l ∧ A l
    · have hcs : a + 2 ≤ Nat.find hc ∧ A (Nat.find hc) := Nat.find_spec hc
      have hcmin : ∀ l < Nat.find hc, ¬ (a + 2 ≤ l ∧ A l) := fun l hl => Nat.find_min hc hl
      generalize Nat.find hc = c at hcs hcmin
      have hc3 : a + 3 ≤ c := by
        by_contra hc'
        have : c = a + 2 := by omega
        rw [this] at hcs; exact hD a ha hb hcs.2
      have hE1 := hH (a + 1) c hb hcs.2 (by omega)
        (fun l hl1 hl2 hA => hcmin l hl2 ⟨by omega, hA⟩)
      have hcm := hB c hcs.2
      have hcm' : c ≠ m - 1 := by intro he; rw [he] at hcs; exact hl hcs.2
      have hc1 : A (c + 1) := by
        rcases hC' c hcs.2 (by omega) (by omega) with h | h
        · exact absurd ⟨by omega, h⟩ (hcmin (c - 1) (by omega))
        · exact h
      have hc1m := hB _ hc1
      have hc1m' : c + 1 ≠ m - 1 := by intro he; rw [he] at hc1; exact hl hc1
      have hE2 := hR (c + 1) hc1 (fun l hl1 hA => by
        by_cases e1 : l = c + 2
        · rw [e1] at hA; exact hD c hcs.2 hc1 hA
        · exact hC a c l ha hcs.2 hA (by omega) (by omega)) (by omega) (by omega)
      obtain ⟨r1, hr1⟩ := hOa
      obtain ⟨r2, hr2⟩ := hE1
      obtain ⟨r3, hr3⟩ := hE2
      omega
    · exact hHd a ha hb ha1 (by omega) hOa
end core
section paths
open StrongPerfectGraph.Main
variable {V : Type*} {G : SimpleGraph V}
theorem noCE {Z : Set V} {L : List V} (h3 : 3 ≤ L.length)
    (hint : ∀ i x, 0 < i → i + 1 < L.length → L[i]? = some x → ¬ IsCompleteTo G x Z) :
    ¬ SPGT.HasCompleteEdge G Z L := by
  rintro ⟨i, u, w, hu, hw, hcu, hcw⟩
  have := lt_of_get hw
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact hint 1 w (by omega) (by omega) hw hcw
  · exact hint i u hi (by omega) hu hcu
theorem par22 [Fintype V] [DecidableEq V] (hG : IsBerge G) {Z : Set V}
    (hZ : IsConnectedSet Gᶜ Z) {L : List V} (hL : IsInducedPath G L) (hLZ : ∀ v ∈ L, v ∉ Z)
    (h3 : 3 ≤ L.length) {u w : V} (hu : L.head? = some u) (hw : L.getLast? = some w)
    (huZ : IsCompleteTo G u Z) (hwZ : IsCompleteTo G w Z)
    (hint : ∀ i x, 0 < i → i + 1 < L.length → L[i]? = some x → ¬ IsCompleteTo G x Z)
    {v : V} (hv : IsCompleteTo G v Z)
    (hvn : ∀ i x, 0 < i → i + 1 < L.length → L[i]? = some x → ¬ G.Adj v x) :
    Even (L.length - 1) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨p, ⟨i, hi0, hi1, hp⟩, hvp⟩ :=
    SPGT.Tools.lemma_2_2 G hG Z hZ L hL hLZ hodd u w hu hw huZ hwZ (noCE h3 hint) v hv
  exact hvn i p hi0 hi1 hp hvp
theorem get_take_drop {P : List V} {j n i : ℕ} (hi : i < n) :
    ((P.drop j).take n)[i]? = P[j + i]? := by
  rw [List.getElem?_take, if_pos hi, List.getElem?_drop]
theorem holeH (hG : IsBerge G) {P : List V} (hP : IsInducedPath G P) {f : V} (hfP : f ∉ P)
    {j k : ℕ} {x z : V} (hx : P[j]? = some x) (hz : P[k]? = some z) (hjk : j + 2 ≤ k)
    (hfx : G.Adj f x) (hfz : G.Adj f z)
    (hgap : ∀ l y, j < l → l < k → P[l]? = some y → ¬ G.Adj f y) : Even (k - j) := by
  have hk := lt_of_get hz
  set L := (P.drop j).take (k - j + 1) with hLdef
  have hlen : L.length = k - j + 1 := by
    simp only [hLdef, List.length_take, List.length_drop]; omega
  have hget : ∀ i, i < k - j + 1 → L[i]? = P[j + i]? := fun i hi => get_take_drop hi
  have hLi : IsInducedPath G L := ip_take (ip_drop hP (by omega)) (by omega)
  have hhd : L.head? = some x := by
    rw [List.head?_eq_getElem?, hget 0 (by omega)]; simpa using hx
  have hlt : L.getLast? = some z := by
    rw [List.getLast?_eq_getElem?, hlen, hget _ (by omega)]
    have : j + (k - j + 1 - 1) = k := by omega
    rw [this]; exact hz
  have := list_apex hG hLi (by omega) hhd hlt (v := f) (fun h => hfP
    ((List.take_sublist _ _).trans (List.drop_sublist _ _) |>.subset h)) (by
    intro w hw
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
    have hil := lt_of_get hi
    rw [hlen] at hil
    rw [hget i hil] at hi
    constructor
    · intro hfw
      by_cases h0 : i = 0
      · left; rw [h0] at hi; simp at hi; rw [hi] at hx; exact Option.some_inj.1 hx
      · by_cases h1 : i = k - j
        · right
          have : j + i = k := by omega
          rw [this, hz] at hi; exact (Option.some_inj.1 hi).symm
        · exact absurd hfw (hgap (j + i) w (by omega) (by omega) hi)
    · rintro (rfl | rfl)
      · exact hfx
      · exact hfz)
  rw [hlen] at this
  simpa using this
end paths
section paths2
open StrongPerfectGraph.Main
variable {V : Type*} {G : SimpleGraph V}
theorem leftL [Fintype V] [DecidableEq V] (hG : IsBerge G) {Z : Set V}
    (hZ : IsConnectedSet Gᶜ Z) {P : List V} (hP : IsInducedPath G P) (hPZ : ∀ v ∈ P, v ∉ Z)
    {f : V} (hfZ : f ∉ Z) (hfP : f ∉ P) (hfc : IsCompleteTo G f Z)
    (h0 : ∀ x, P[0]? = some x → IsCompleteTo G x Z)
    (hlast : ∀ x, P[P.length - 1]? = some x → IsCompleteTo G x Z)
    (hint : ∀ i x, 0 < i → i + 1 < P.length → P[i]? = some x → ¬ IsCompleteTo G x Z)
    {a : ℕ} {xa : V} (hxa : P[a]? = some xa) (hfa : G.Adj f xa)
    (hmin : ∀ l y, l < a → P[l]? = some y → ¬ G.Adj f y) (h1 : 1 ≤ a)
    (h3 : a + 3 ≤ P.length) : Odd a := by
  set L := P.take (a + 1) ++ [f] with hLdef
  have hlen : L.length = a + 2 := by
    simp only [hLdef, List.length_append, List.length_take, List.length_singleton]; omega
  have hget : ∀ i, i < a + 1 → L[i]? = P[i]? := by
    intro i hi
    rw [hLdef, List.getElem?_append_left (by simp; omega), List.getElem?_take, if_pos hi]
  have hgetf : L[a + 1]? = some f := by
    rw [hLdef, List.getElem?_append_right (by simp)]
    simp [show min (a + 1) P.length = a + 1 by omega]
  have hLi : IsInducedPath G L := by
    refine ip_snoc (ip_take hP (by omega)) (fun h => hfP ((List.take_sublist _ _).subset h)) ?_
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    have hil := lt_of_get hi
    simp only [List.length_take] at hil
    rw [List.getElem?_take, if_pos (by omega)] at hi
    rw [List.getLast?_eq_getElem?, List.length_take, List.getElem?_take, if_pos (by omega),
      show min (a + 1) P.length - 1 = a by omega, G.adj_comm]
    constructor
    · intro hfx
      by_cases hia : i = a
      · rw [← hia]; exact hi
      · exact absurd hfx (hmin i x (by omega) hi)
    · intro hx'
      have e : x = xa := Option.some_inj.1 (hx'.symm.trans hxa)
      rw [e]; exact hfa
  obtain ⟨x0, hx0⟩ : ∃ x0, P[0]? = some x0 := ⟨P[0], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨xl, hxl⟩ : ∃ xl, P[P.length - 1]? = some xl :=
    ⟨P[P.length - 1], List.getElem?_eq_getElem (by omega)⟩
  have hE := par22 hG hZ hLi (fun v hv => by
      rw [hLdef, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hPZ v ((List.take_sublist _ _).subset hv)
      · exact hfZ) (by omega)
    (u := x0) (w := f) (by rw [List.head?_eq_getElem?, hget 0 (by omega), hx0])
    (by rw [List.getLast?_eq_getElem?, hlen]; exact hgetf) (h0 x0 hx0) hfc
    (fun i x hi0 hi1 hx => by
      rw [hlen] at hi1
      rw [hget i (by omega)] at hx
      exact hint i x hi0 (by omega) hx) (hlast xl hxl)
    (fun i x hi0 hi1 hx => by
      rw [hlen] at hi1
      rw [hget i (by omega)] at hx
      rw [ip_adj hP hxl hx]; omega)
  rw [hlen] at hE
  obtain ⟨r, hr⟩ := hE
  exact ⟨r - 1, by omega⟩
theorem rightR [Fintype V] [DecidableEq V] (hG : IsBerge G) {Z : Set V}
    (hZ : IsConnectedSet Gᶜ Z) {P : List V} (hP : IsInducedPath G P) (hPZ : ∀ v ∈ P, v ∉ Z)
    (hPe : Even P.length)
    {f : V} (hfZ : f ∉ Z) (hfP : f ∉ P) (hfc : IsCompleteTo G f Z)
    (h0 : ∀ x, P[0]? = some x → IsCompleteTo G x Z)
    (hlast : ∀ x, P[P.length - 1]? = some x → IsCompleteTo G x Z)
    (hint : ∀ i x, 0 < i → i + 1 < P.length → P[i]? = some x → ¬ IsCompleteTo G x Z)
    {b : ℕ} {xb : V} (hxb : P[b]? = some xb) (hfb : G.Adj f xb)
    (hmax : ∀ l y, b < l → P[l]? = some y → ¬ G.Adj f y) (h2 : 2 ≤ b)
    (h3 : b + 2 ≤ P.length) : Even b := by
  set L := f :: P.drop b with hLdef
  have hlen : L.length = P.length - b + 1 := by
    simp only [hLdef, List.length_cons, List.length_drop]
  have hget : ∀ i, L[i + 1]? = P[b + i]? := by
    intro i; rw [hLdef, List.getElem?_cons_succ, List.getElem?_drop]
  have hLi : IsInducedPath G L := by
    refine ip_cons (ip_drop hP (by omega)) (fun h => hfP ((List.drop_sublist _ _).subset h)) ?_
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    rw [List.getElem?_drop] at hi
    rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
    constructor
    · intro hfx
      by_cases hia : i = 0
      · rw [hia, Nat.add_zero] at hi; exact hi
      · exact absurd hfx (hmax (b + i) x (by omega) hi)
    · intro hx'
      have e : x = xb := Option.some_inj.1 (hx'.symm.trans hxb)
      rw [e]; exact hfb
  obtain ⟨x0, hx0⟩ : ∃ x0, P[0]? = some x0 := ⟨P[0], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨xl, hxl⟩ : ∃ xl, P[P.length - 1]? = some xl :=
    ⟨P[P.length - 1], List.getElem?_eq_getElem (by omega)⟩
  have hE := par22 hG hZ hLi (fun v hv => by
      rw [hLdef, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hfZ
      · exact hPZ v ((List.drop_sublist _ _).subset hv)) (by omega)
    (u := f) (w := xl) (by rw [hLdef]; rfl)
    (by
      rw [List.getLast?_eq_getElem?, hlen, show P.length - b + 1 - 1 = (P.length - b - 1) + 1 by omega,
        hget, show b + (P.length - b - 1) = P.length - 1 by omega]; exact hxl) hfc (hlast xl hxl)
    (fun i x hi0 hi1 hx => by
      rw [hlen] at hi1
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hget i] at hx
      exact hint (b + i) x (by omega) (by omega) hx) (h0 x0 hx0)
    (fun i x hi0 hi1 hx => by
      rw [hlen] at hi1
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hget i] at hx
      rw [ip_adj hP hx0 hx]; omega)
  rw [hlen] at hE
  obtain ⟨r, hr⟩ := hE
  obtain ⟨k, hk⟩ := hPe
  exact ⟨k - r, by omega⟩
end paths2
section gen0
variable {V : Type*}
theorem single_of_head_last {l : List V} (hnd : l.Nodup) {z : V} (h1 : l.head? = some z)
    (h2 : l.getLast? = some z) : l = [z] := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h1
  · simp at h1; rw [h1]
  · exfalso
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hm : (a :: b :: t).getLast (by simp) ∈ b :: t := by
      rw [List.getLast_cons (by simp)]; exact List.getLast_mem _
    rw [List.getLast?_eq_getLast (by simp), Option.some.injEq] at h2
    rw [h2] at hm
    exact (List.nodup_cons.1 hnd).1 hm
end gen0
section app
open StrongPerfectGraph.Main SPGT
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
theorem single_of_N (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V}
    (h1 : (R u v).head? = some z) (h2 : z ∈ appN J R v) : R u v = [z] := by
  have hl := (memN' hR huv (mem_of_head h1)).1 h2
  exact single_of_head_last (rung_ip hR huv).2.1 h1 hl
theorem col_tri (hR : IsAppearance J G R) {u b c : W} (hub : J.Adj u b) (huc : J.Adj u c)
    (hcb : J.Adj c b) (h1 : (R u b).length = 1) (h2 : (R u c).length = 1)
    (h3 : (R c b).length = 1) : False := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have e1 := hcol u b hub
  have e2 := hcol u c huc
  have e3 := hcol c b hcb
  rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  push_cast at e1 e2 e3
  generalize col u = x at e1 e2 e3
  generalize col b = y at e1 e2 e3
  generalize col c = z at e1 e2 e3
  revert x y z
  decide
end app
section app1
open StrongPerfectGraph.Main SPGT
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem sat_use (hR : IsAppearance J G R) {X : Set V} (hs : Saturates J (appS R) (appN J R) X)
    {u v w : W} (huv : J.Adj u v) (huw : J.Adj u w) {x y : V} (hx : (R u v).head? = some x)
    (hy : (R u w).head? = some y) (hxX : x ∉ X) (hyX : y ∉ X) : v = w := by
  apply hs u v w huv huw
  · intro hsub; exact hxX (hsub ⟨headN hR huv hx, mem_of_head hx⟩)
  · intro hsub; exact hyX (hsub ⟨headN hR huw hy, mem_of_head hy⟩)
theorem side (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {i : ℕ} {x : V}
    (hx : (R u v)[i]? = some x) {y : V} (hy : y ∈ appVerts J R) (hxy : G.Adj x y) :
    ((∃ j, j + 1 = i ∧ (R u v)[j]? = some y) ∨ (i = 0 ∧ y ∈ appN J R u)) ∨
    ((R u v)[i + 1]? = some y ∨ (i + 1 = (R u v).length ∧ y ∈ appN J R v)) := by
  obtain ⟨c, d, hcd, hyc⟩ := hy
  have hxm := mem_of_get hx
  by_cases hs : s(u, v) = s(c, d)
  · have hyuv : y ∈ R u v := by
      rcases sym2_cases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2] at hyc; exact hyc
      · rw [← h1, ← h2] at hyc; exact (mem_rev hR huv).1 hyc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hyuv
    rcases (ip_adj (rung_ip hR huv) hx hk).1 hxy with h | h
    · right; left; rw [h]; exact hk
    · left; left; exact ⟨k, h, hk⟩
  · obtain ⟨t, ht1, -, hxN, hyN⟩ := adj_cross hR huv hcd hs hxm hyc hxy
    rcases ht1 with rfl | rfl
    · left; right
      refine ⟨?_, hyN⟩
      have := (memN hR huv hxm).1 hxN
      rw [List.head?_eq_getElem?] at this
      exact nd_idx (rung_ip hR huv).2.1 hx this
    · right; right
      refine ⟨?_, hyN⟩
      have h1 := (memN' hR huv hxm).1 hxN
      rw [List.getLast?_eq_getElem?] at h1
      have h2 := nd_idx (rung_ip hR huv).2.1 hx h1
      have h3 := lt_of_get hx; omega
theorem lft_lft (hR : IsAppearance J G R) {u v : W} {i : ℕ} {y z : V}
    (hy : (∃ j, j + 1 = i ∧ (R u v)[j]? = some y) ∨ (i = 0 ∧ y ∈ appN J R u))
    (hz : (∃ j, j + 1 = i ∧ (R u v)[j]? = some z) ∨ (i = 0 ∧ z ∈ appN J R u)) (hyz : y ≠ z) :
    G.Adj y z := by
  rcases hy with ⟨j, hj, hjy⟩ | ⟨hi, hyN⟩ <;> rcases hz with ⟨k, hk, hkz⟩ | ⟨hi', hzN⟩
  · have : j = k := by omega
    subst this; rw [hjy] at hkz; exact absurd (Option.some_inj.1 hkz) hyz
  · omega
  · omega
  · exact adjN hR hyN hzN hyz
theorem rgt_rgt (hR : IsAppearance J G R) {u v : W} {i : ℕ} {y z : V}
    (hy : (R u v)[i + 1]? = some y ∨ (i + 1 = (R u v).length ∧ y ∈ appN J R v))
    (hz : (R u v)[i + 1]? = some z ∨ (i + 1 = (R u v).length ∧ z ∈ appN J R v)) (hyz : y ≠ z) :
    G.Adj y z := by
  rcases hy with hy | ⟨hi, hyN⟩ <;> rcases hz with hz | ⟨hi', hzN⟩
  · rw [hy] at hz; exact absurd (Option.some_inj.1 hz) hyz
  · have := lt_of_get hy; omega
  · have := lt_of_get hz; omega
  · exact adjN hR hyN hzN hyz
theorem claw (hR : IsAppearance J G R) {x : V} (hx : x ∈ appVerts J R) {y1 y2 y3 : V}
    (h1 : y1 ∈ appVerts J R) (h2 : y2 ∈ appVerts J R) (h3 : y3 ∈ appVerts J R)
    (a1 : G.Adj x y1) (a2 : G.Adj x y2) (a3 : G.Adj x y3) (n12 : y1 ≠ y2) (n13 : y1 ≠ y3)
    (n23 : y2 ≠ y3) : G.Adj y1 y2 ∨ G.Adj y1 y3 ∨ G.Adj y2 y3 := by
  obtain ⟨u, v, huv, hxm⟩ := hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hxm
  rcases side hR huv hi h1 a1 with s1 | s1 <;> rcases side hR huv hi h2 a2 with s2 | s2 <;>
    rcases side hR huv hi h3 a3 with s3 | s3
  · exact Or.inl (lft_lft hR s1 s2 n12)
  · exact Or.inl (lft_lft hR s1 s2 n12)
  · exact Or.inr (Or.inl (lft_lft hR s1 s3 n13))
  · exact Or.inr (Or.inr (rgt_rgt hR s2 s3 n23))
  · exact Or.inr (Or.inr (lft_lft hR s2 s3 n23))
  · exact Or.inr (Or.inl (rgt_rgt hR s1 s3 n13))
  · exact Or.inl (rgt_rgt hR s1 s2 n12)
  · exact Or.inl (rgt_rgt hR s1 s2 n12)
theorem mixed (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {i : ℕ} {x y z : V}
    (hx : (R u v)[i]? = some x)
    (hy : (∃ j, j + 1 = i ∧ (R u v)[j]? = some y) ∨ (i = 0 ∧ y ∈ appN J R u))
    (hz : (R u v)[i + 1]? = some z ∨ (i + 1 = (R u v).length ∧ z ∈ appN J R v))
    (hyx : y ≠ x) (hzx : z ≠ x) (hyz : G.Adj y z) : False := by
  have hip := rung_ip hR huv
  have hnd := hip.2.1
  have hlen := lt_of_get hx
  rcases hy with ⟨j, hj, hjy⟩ | ⟨hi0, hyN⟩ <;> rcases hz with hz | ⟨hil, hzN⟩
  · rw [ip_adj hip hjy hz] at hyz; omega
  · obtain ⟨w, hvw, hzh⟩ := hzN
    by_cases hwu : w = u
    · rw [hwu] at hzh
      rw [rev hR huv, List.head?_reverse, List.getLast?_eq_getElem?,
        show (R u v).length - 1 = i by omega, hx] at hzh
      exact hzx (Option.some_inj.1 hzh).symm
    · have hs : s(u, v) ≠ s(v, w) := by
        intro he; rcases sym2_cases he with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact huv.ne h1
        · exact hwu h1.symm
      obtain ⟨t, ht1, ht2, hyN, -⟩ :=
        adj_cross hR huv hvw hs (mem_of_get hjy) (mem_of_head hzh) hyz
      have htv : t = v := by
        rcases ht1 with h | h
        · rcases ht2 with h' | h'
          · exact absurd (h.symm.trans h') huv.ne
          · exact absurd (h'.symm.trans h) hwu
        · exact h
      rw [htv] at hyN
      have h1 := (memN' hR huv (mem_of_get hjy)).1 hyN
      rw [List.getLast?_eq_getElem?] at h1
      have h2 := nd_idx hnd hjy h1
      omega
  · obtain ⟨w, huw, hyh⟩ := hyN
    by_cases hwv : w = v
    · rw [hwv, List.head?_eq_getElem?, ← hi0, hx] at hyh
      exact hyx (Option.some_inj.1 hyh).symm
    · have hs : s(u, v) ≠ s(u, w) := by
        intro he; rcases sym2_cases he with ⟨-, h1⟩ | ⟨-, h1⟩
        · exact hwv h1.symm
        · exact huv.ne h1.symm
      obtain ⟨t, ht1, ht2, hzN, -⟩ :=
        adj_cross hR huv huw hs (mem_of_get hz) (mem_of_head hyh) hyz.symm
      have htu : t = u := by
        rcases ht1 with h | h
        · exact h
        · rcases ht2 with h' | h'
          · exact absurd (h.symm.trans h') huv.ne.symm
          · exact absurd (h'.symm.trans h) hwv
      rw [htu] at hzN
      have h1 := (memN hR huv (mem_of_get hz)).1 hzN
      rw [List.head?_eq_getElem?] at h1
      have h2 := nd_idx hnd hz h1
      omega
  · obtain ⟨c, huc, hyh⟩ := hyN
    obtain ⟨d, hvd, hzh⟩ := hzN
    have hcv : c ≠ v := by
      intro hc; rw [hc, List.head?_eq_getElem?, ← hi0, hx] at hyh
      exact hyx (Option.some_inj.1 hyh).symm
    have hdu : d ≠ u := by
      intro hd
      rw [hd, rev hR huv, List.head?_reverse, List.getLast?_eq_getElem?,
        show (R u v).length - 1 = i by omega, hx] at hzh
      exact hzx (Option.some_inj.1 hzh).symm
    have hs : s(u, c) ≠ s(v, d) := by
      intro he; rcases sym2_cases he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact huv.ne h1
      · exact hdu h1.symm
    obtain ⟨t, ht1, ht2, hyN, hzN⟩ :=
      adj_cross hR huc hvd hs (mem_of_head hyh) (mem_of_head hzh) hyz
    have htc : t = c ∧ t = d := by
      rcases ht1 with h | h
      · rcases ht2 with h' | h'
        · exact absurd (h.symm.trans h') huv.ne
        · exact absurd (h'.symm.trans h) hdu
      · rcases ht2 with h' | h'
        · exact absurd (h.symm.trans h') hcv
        · exact ⟨h, h'⟩
    obtain ⟨e1, e2⟩ := htc
    rw [e1] at hyN hzN
    have hdc : d = c := e2.symm.trans e1
    rw [hdc] at hvd hzh
    have q1 := single_of_N hR huc hyh hyN
    have q2 := single_of_N hR hvd hzh hzN
    exact col_tri hR huv huc hvd.symm (by omega) (by rw [q1]; rfl)
      (by rw [rev hR hvd, q2]; rfl)
theorem tri (hR : IsAppearance J G R) {x y z : V} (hx : x ∈ appVerts J R)
    (hy : y ∈ appVerts J R) (hz : z ∈ appVerts J R)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ∃ t, x ∈ appN J R t ∧ y ∈ appN J R t ∧ z ∈ appN J R t := by
  obtain ⟨u, v, huv, hxm⟩ := hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hxm
  rcases side hR huv hi hy hxy with sy | sy <;> rcases side hR huv hi hz hxz with sz | sz
  · rcases sy with ⟨j, hj, hjy⟩ | ⟨hi0, hyN⟩ <;> rcases sz with ⟨k, hk, hkz⟩ | ⟨hi0', hzN⟩
    · have : j = k := by omega
      subst this; rw [hjy] at hkz; exact absurd (Option.some_inj.1 hkz) hyz.ne
    · omega
    · omega
    · rw [hi0] at hi
      exact ⟨u, headN hR huv (by rw [List.head?_eq_getElem?]; exact hi), hyN, hzN⟩
  · exact (mixed hR huv hi sy sz hxy.ne.symm hxz.ne.symm hyz).elim
  · exact (mixed hR huv hi sz sy hxz.ne.symm hxy.ne.symm hyz.symm).elim
  · rcases sy with hy' | ⟨hil, hyN⟩ <;> rcases sz with hz' | ⟨hil', hzN⟩
    · rw [hy'] at hz'; exact absurd (Option.some_inj.1 hz') hyz.ne
    · have := lt_of_get hy'; omega
    · have := lt_of_get hz'; omega
    · refine ⟨v, lastN hR huv ?_, hyN, hzN⟩
      rw [List.getLast?_eq_getElem?, show (R u v).length - 1 = i by omega]; exact hi
theorem inter_eq (hR : IsAppearance J G R) {t t' : W} (htt : t ≠ t') {x y : V}
    (hx : x ∈ appN J R t) (hx' : x ∈ appN J R t') (hy : y ∈ appN J R t)
    (hy' : y ∈ appN J R t') : x = y := by
  obtain ⟨c, htc, hxh⟩ := hx
  obtain ⟨d, htd, hyh⟩ := hy
  have hc : t' = c := by
    rcases appN_end hR htc (mem_of_head hxh) hx' with h | h
    · exact absurd h.symm htt
    · exact h
  have hd : t' = d := by
    rcases appN_end hR htd (mem_of_head hyh) hy' with h | h
    · exact absurd h.symm htt
    · exact h
  rw [← hc] at hxh; rw [← hd] at hyh
  rw [hxh] at hyh; exact Option.some_inj.1 hyh
end app1
section hard
open StrongPerfectGraph.Main SPGT
variable {V : Type*} {G : SimpleGraph V}
theorem berge_compl (hG : IsBerge G) : IsBerge Gᶜ :=
  ⟨hG.2, by rw [compl_compl]; exact hG.1⟩
theorem conn_of_ip {G : SimpleGraph V} {f : List V} (hf : IsInducedPath G f) :
    IsConnectedSet G {v | v ∈ f} := by
  have hpos : 0 < f.length := List.length_pos_iff.mpr hf.1
  have hstep : ∀ i (hi : i < f.length),
      (G.induce {v | v ∈ f}).Reachable ⟨f[0], List.getElem_mem _⟩ ⟨f[i], List.getElem_mem _⟩ := by
    intro i hi
    induction i with
    | zero => rfl
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show G.Adj f[k] f[k + 1]
      have := (hf.2.2 ⟨k, by omega⟩ ⟨k + 1, hi⟩).mpr (Or.inl rfl)
      simpa using this
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact (hstep i hi).symm.trans (hstep j hj)
theorem conn_tail {Q : List V} (hQ : IsInducedPath Gᶜ Q) (h2 : 2 ≤ Q.length) :
    IsConnectedSet Gᶜ {y | y ∈ Q.tail} := by
  rcases Q with _ | ⟨q, t⟩
  · simp at h2
  · exact conn_of_ip (ip_tail hQ (by intro h; subst h; simp at h2))
theorem conn_dropLast {Q : List V} (hQ : IsInducedPath Gᶜ Q) (h2 : 2 ≤ Q.length) :
    IsConnectedSet Gᶜ {y | y ∈ Q.dropLast} := by
  have := conn_tail (ip_rev hQ) (by simpa using h2)
  have e : {y | y ∈ Q.reverse.tail} = {y | y ∈ Q.dropLast} := by
    ext y; simp [List.tail_reverse]
  rwa [e] at this
theorem last_mem_tail {Q : List V} (h2 : 2 ≤ Q.length) {z : V} (hz : Q.getLast? = some z) :
    z ∈ Q.tail := by
  rcases Q with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h2
  · simp at h2
  · simp only [List.tail_cons]
    rw [List.getLast?_cons_cons] at hz
    exact List.mem_of_getLast? hz
theorem mem_tail_or_head {Q : List V} {y : V} (hy : y ∈ Q) : y ∈ Q.tail ∨ Q.head? = some y := by
  rcases Q with _ | ⟨q, t⟩
  · simp at hy
  · rcases List.mem_cons.1 hy with rfl | h
    · right; rfl
    · left; exact h
theorem mem_dropLast_or_last {Q : List V} {y : V} (hy : y ∈ Q) :
    y ∈ Q.dropLast ∨ Q.getLast? = some y := by
  have := mem_tail_or_head (List.mem_reverse.2 hy)
  rw [List.tail_reverse, List.mem_reverse, List.head?_reverse] at this; exact this
theorem hard [Fintype V] [DecidableEq V] (hG : IsBerge G) {Q : List V}
    (hQ : IsInducedPath Gᶜ Q) (hQ3 : 3 ≤ Q.length) (heven : Even (Q.length - 1))
    {P : List V} (hP : IsInducedPath G P) (hPQ : ∀ v ∈ P, v ∉ Q) (hPe : Even P.length)
    (h0 : ∀ x, P[0]? = some x → ∀ y ∈ Q, G.Adj x y)
    (hlast : ∀ x, P[P.length - 1]? = some x → ∀ y ∈ Q, G.Adj x y)
    (hint : ∀ i x, 0 < i → i + 1 < P.length → P[i]? = some x → ¬ ∀ y ∈ Q, G.Adj x y)
    {a : ℕ} {xa xb : V} (hxa : P[a]? = some xa) (hxb : P[a + 1]? = some xb) (ha1 : 1 ≤ a)
    (ha3 : a + 3 ≤ P.length) (hOa : Odd a)
    (hta : ∀ y ∈ Q.tail, G.Adj xa y) (hdb : ∀ y ∈ Q.dropLast, G.Adj xb y) : False := by
  have c8 : ∀ h1 h2 : V, (∀ y ∈ Q.tail, G.Adj h1 y) → (¬ ∀ y ∈ Q, G.Adj h1 y) →
      (∀ y ∈ Q.dropLast, G.Adj h2 y) → (¬ ∀ y ∈ Q, G.Adj h2 y) → G.Adj h1 h2 := by
    intro h1 h2 a1 n1 a2 n2
    push Not at n1 n2
    exact SPGT.S58.lemma_6_1_even_claim8 G hG Q hQ hQ3 heven h1 h2 a1 n1 a2 n2
  have hna : ¬ ∀ y ∈ Q, G.Adj xa y := hint a xa (by omega) (by omega) hxa
  have hnb : ¬ ∀ y ∈ Q, G.Adj xb y := hint (a + 1) xb (by omega) (by omega) hxb
  obtain ⟨x0, hx0⟩ : ∃ x0, P[0]? = some x0 := ⟨P[0], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨xl, hxl⟩ : ∃ xl, P[P.length - 1]? = some xl :=
    ⟨P[P.length - 1], List.getElem?_eq_getElem (by omega)⟩
  have hPQt : ∀ v ∈ P, v ∉ Q.tail := fun v hv h => hPQ v hv (List.mem_of_mem_tail h)
  have hPQd : ∀ v ∈ P, v ∉ Q.dropLast := fun v hv h => hPQ v hv (List.dropLast_subset _ h)
  have ha_eq : a = 1 := by
    by_contra hne
    have hLi : IsInducedPath G (P.take (a + 1)) := ip_take hP (by omega)
    have hlen : (P.take (a + 1)).length = a + 1 := by simp; omega
    have hget : ∀ i, i < a + 1 → (P.take (a + 1))[i]? = P[i]? := fun i hi => by
      rw [List.getElem?_take, if_pos hi]
    have hE := par22 hG (conn_tail hQ (by omega)) hLi
      (fun v hv => hPQt v ((List.take_sublist _ _).subset hv)) (by omega)
      (u := x0) (w := xa) (by rw [List.head?_eq_getElem?, hget 0 (by omega), hx0])
      (by rw [List.getLast?_eq_getElem?, hlen, hget _ (by omega), Nat.add_sub_cancel]; exact hxa)
      (fun y hy => h0 x0 hx0 y (List.mem_of_mem_tail hy)) hta
      (fun i x hi0 hi1 hx hc => by
        rw [hlen] at hi1
        rw [hget i (by omega)] at hx
        have := c8 x xb hc (hint i x hi0 (by omega) hx) hdb hnb
        rw [ip_adj hP hx hxb] at this; omega)
      (v := xl) (fun y hy => hlast xl hxl y (List.mem_of_mem_tail hy))
      (fun i x hi0 hi1 hx => by
        rw [hlen] at hi1
        rw [hget i (by omega)] at hx
        rw [ip_adj hP hxl hx]; omega)
    rw [hlen] at hE
    obtain ⟨r, hr⟩ := hE; obtain ⟨r', hr'⟩ := hOa; omega
  subst ha_eq
  have hm4 : P.length = 4 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hPe
    have hLi : IsInducedPath G (P.drop 2) := ip_drop hP (by omega)
    have hlen : (P.drop 2).length = P.length - 2 := by simp
    have hget : ∀ i, (P.drop 2)[i]? = P[2 + i]? := fun i => by rw [List.getElem?_drop]
    have hE := par22 hG (conn_dropLast hQ (by omega)) hLi
      (fun v hv => hPQd v ((List.drop_sublist _ _).subset hv)) (by omega)
      (u := xb) (w := xl) (by rw [List.head?_eq_getElem?, hget 0]; simpa using hxb)
      (by
        rw [List.getLast?_eq_getElem?, hlen, hget,
          show 2 + (P.length - 2 - 1) = P.length - 1 by omega]; exact hxl)
      hdb (fun y hy => hlast xl hxl y (List.dropLast_subset _ hy))
      (fun i x hi0 hi1 hx hc => by
        rw [hlen] at hi1
        rw [hget i] at hx
        have := c8 xa x hta hna hc (hint (2 + i) x (by omega) (by omega) hx)
        rw [ip_adj hP hxa hx] at this; omega)
      (v := x0) (fun y hy => h0 x0 hx0 y (List.dropLast_subset _ hy))
      (fun i x hi0 hi1 hx => by
        rw [hlen] at hi1
        rw [hget i] at hx
        rw [ip_adj hP hx0 hx]; omega)
    rw [hlen] at hE
    obtain ⟨r, hr⟩ := hE; omega
  rw [hm4] at hxl
  have hxb' : P[2]? = some xb := hxb
  have hnd := hP.2.1
  have nQ : ∀ (i : ℕ) (x : V), P[i]? = some x → x ∉ Q := fun i x h => hPQ x (mem_of_get h)
  have ne : ∀ (i j : ℕ) (x y : V), P[i]? = some x → P[j]? = some y → i ≠ j → x ≠ y := by
    intro i j x y hx hy hij hxy; subst hxy; exact hij (nd_idx hnd hx hy)
  have adj : ∀ (i j : ℕ) (x y : V), P[i]? = some x → P[j]? = some y → (G.Adj x y ↔ (i + 1 = j ∨ j + 1 = i)) :=
    fun i j x y hx hy => ip_adj hP hx hy
  obtain ⟨y2, hy2Q, hy2⟩ : ∃ y ∈ Q, ¬ G.Adj xb y := by push Not at hnb; exact hnb
  have hy2l : Q.getLast? = some y2 := by
    rcases mem_dropLast_or_last hy2Q with h | h
    · exact absurd (hdb y2 h) hy2
    · exact h
  obtain ⟨y1, hy1Q, hy1⟩ : ∃ y ∈ Q, ¬ G.Adj xa y := by push Not at hna; exact hna
  have hy1h : Q.head? = some y1 := by
    rcases mem_tail_or_head hy1Q with h | h
    · exact absurd (hta y1 h) hy1
    · exact h
  have cadj : ∀ p q : V, Gᶜ.Adj p q ↔ p ≠ q ∧ ¬ G.Adj p q := fun p q => SimpleGraph.compl_adj G p q
  have hL1 : IsInducedPath Gᶜ (Q ++ [xb]) := by
    refine ip_snoc hQ (nQ 2 xb hxb') (fun x hx => ?_)
    rw [cadj]
    constructor
    · rintro ⟨-, hn⟩
      rcases mem_dropLast_or_last hx with h | h
      · exact absurd (hdb x h).symm hn
      · exact h
    · intro h
      rw [hy2l] at h
      rw [← Option.some_inj.1 h]
      exact ⟨fun e => nQ 2 xb hxb' (e ▸ hy2Q), fun h' => hy2 h'.symm⟩
  have hL2 : IsInducedPath Gᶜ (Q ++ [xb] ++ [x0]) := by
    refine ip_snoc hL1 ?_ (fun x hx => ?_)
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨nQ 0 x0 hx0, ne 0 2 x0 xb hx0 hxb' (by omega)⟩
    · rw [cadj, List.getLast?_append, List.getLast?_singleton]
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · constructor
        · rintro ⟨-, hn⟩; exact absurd (h0 x0 hx0 x hx).symm hn
        · intro h
          have e : xb = x := Option.some_inj.1 (by simpa using h)
          exact absurd (e ▸ hx) (nQ 2 xb hxb')
      · rw [hx]
        constructor
        · intro _; simp
        · intro _
          refine ⟨ne 2 0 xb x0 hxb' hx0 (by omega), ?_⟩
          rw [adj 2 0 xb x0 hxb' hx0]; omega
  have hL3 : IsInducedPath Gᶜ (Q ++ [xb] ++ [x0] ++ [xl]) := by
    refine ip_snoc hL2 ?_ (fun x hx => ?_)
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨nQ 3 xl hxl, ne 3 2 xl xb hxl hxb' (by omega)⟩, ne 3 0 xl x0 hxl hx0 (by omega)⟩
    · rw [cadj, List.getLast?_append, List.getLast?_singleton]
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx
      · constructor
        · rintro ⟨-, hn⟩
          exact absurd (hlast xl (by rw [hm4]; exact hxl) x hx).symm hn
        · intro h
          have e : x0 = x := Option.some_inj.1 (by simpa using h)
          exact absurd (e ▸ hx) (nQ 0 x0 hx0)
      · rw [hx]
        constructor
        · rintro ⟨-, hn⟩
          exact absurd ((adj 2 3 _ _ hxb' hxl).2 (by omega)) hn
        · intro h
          have e : x0 = xb := Option.some_inj.1 (by simpa using h)
          exact absurd e (ne 0 2 x0 xb hx0 hxb' (by omega))
      · rw [hx]
        constructor
        · intro _; simp
        · intro _
          refine ⟨ne 0 3 x0 xl hx0 hxl (by omega), ?_⟩
          rw [adj 0 3 x0 xl hx0 hxl]; omega
  have hxa' : P[1]? = some xa := hxa
  have hE := list_apex (berge_compl hG) hL3 (by simp only [List.length_append, List.length_singleton]; omega)
    (x := y1) (z := xl) (by simp [List.head?_append, hy1h])
    (by simp) (v := xa) (by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨⟨nQ 1 xa hxa', ne 1 2 xa xb hxa' hxb' (by omega)⟩, ne 1 0 xa x0 hxa' hx0 (by omega)⟩,
        ne 1 3 xa xl hxa' hxl (by omega)⟩) (by
      intro w hw
      rw [cadj]
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with ((hw | rfl) | rfl) | rfl
      · have hwl : w ≠ xl := fun e => nQ 3 xl hxl (e ▸ hw)
        have hwa : xa ≠ w := fun e => nQ 1 xa hxa' (e ▸ hw)
        constructor
        · rintro ⟨-, hn⟩
          left
          rcases mem_tail_or_head hw with h | h
          · exact absurd (hta w h) hn
          · rw [hy1h] at h; exact (Option.some_inj.1 h).symm
        · rintro (rfl | rfl)
          · exact ⟨hwa, hy1⟩
          · exact absurd rfl hwl
      · constructor
        · rintro ⟨-, hn⟩; exact absurd ((adj 1 2 _ _ hxa' hxb').2 (by omega)) hn
        · rintro (e | e)
          · exact absurd (e ▸ hy1Q) (nQ 2 _ hxb')
          · exact absurd e (ne 2 3 _ _ hxb' hxl (by omega))
      · constructor
        · rintro ⟨-, hn⟩; exact absurd ((adj 1 0 _ _ hxa' hx0).2 (by omega)) hn
        · rintro (e | e)
          · exact absurd (e ▸ hy1Q) (nQ 0 _ hx0)
          · exact absurd e (ne 0 3 _ _ hx0 hxl (by omega))
      · constructor
        · intro _; right; rfl
        · intro _
          refine ⟨ne 1 3 xa _ hxa' hxl (by omega), ?_⟩
          rw [adj 1 3 _ _ hxa' hxl]; omega)
  simp only [List.length_append, List.length_singleton] at hE
  obtain ⟨r, hr⟩ := hE; obtain ⟨r', hr'⟩ := heven; omega
end hard
end SPGT.S61e2L
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S61e2L
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ2 : 2 ≤ Q.length) (hQY : ∀ y, y ∈ Y ↔ y ∈ Q) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hS1 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}})
    (hS2 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}})
    (heven : Even (Q.length - 1))
    (Z : Set V) (hZ : Z = Y ∨ Z = {y | y ∈ Q.tail} ∨ Z = {y | y ∈ Q.dropLast})
    (P : List V) (hP : IsInducedPath G P) (hPa : ∀ x ∈ P, x ∈ appVerts J R) (hP4 : 4 ≤ P.length)
    (hPe : Even P.length) (hhd : ∀ x ∈ P.head?, IsCompleteTo G x Z)
    (hlt : ∀ x ∈ P.getLast?, IsCompleteTo G x Z) (hint : ∀ x ∈ P.tail.dropLast, ¬ IsCompleteTo G x Z)
    (f : V) (hf : f ∈ appVerts J R) (hfZ : IsCompleteTo G f Z) :
    (∀ x ∈ P.take 2, f = x ∨ G.Adj f x) ∨ (∀ x ∈ P.reverse.take 2, f = x ∨ G.Adj f x) := by
  classical
  have hQ3 : 3 ≤ Q.length := by obtain ⟨k, hk⟩ := heven; omega
  have hYapp : ∀ y ∈ Q, y ∉ appVerts J R := by
    intro y hy happ
    obtain ⟨u, v, huv, hm⟩ := happ
    exact (hYm y ((hQY y).2 hy)).1 ⟨u, v, huv, hm⟩
  have hZQ : ∀ z ∈ Z, z ∈ Q := by
    intro z hz
    rcases hZ with h | h | h <;> rw [h] at hz
    · exact (hQY z).1 hz
    · exact List.mem_of_mem_tail hz
    · exact List.dropLast_subset _ hz
  have hPZ : ∀ v ∈ P, v ∉ Z := fun v hv hz => hYapp v (hZQ v hz) (hPa v hv)
  have hPQ : ∀ v ∈ P, v ∉ Q := fun v hv hq => hYapp v hq (hPa v hv)
  have hfZ' : f ∉ Z := fun hz => hYapp f (hZQ f hz) hf
  have hZc : IsConnectedSet Gᶜ Z := by
    rcases hZ with h | h | h <;> rw [h]
    · have e : Y = {v | v ∈ Q} := Set.ext hQY
      rw [e]; exact conn_of_ip hQ
    · exact conn_tail hQ hQ2
    · exact conn_dropLast hQ hQ2
  have h0 : ∀ x, P[0]? = some x → IsCompleteTo G x Z := fun x hx =>
    hhd x (by rw [List.head?_eq_getElem?]; exact hx)
  have hlast : ∀ x, P[P.length - 1]? = some x → IsCompleteTo G x Z := fun x hx =>
    hlt x (by rw [List.getLast?_eq_getElem?]; exact hx)
  have hint' : ∀ i x, 0 < i → i + 1 < P.length → P[i]? = some x → ¬ IsCompleteTo G x Z := by
    intro i x hi0 hi1 hx
    apply hint x
    rcases P with _ | ⟨p, t⟩
    · simp at hx
    · simp only [List.tail_cons]
      simp only [List.length_cons] at hi1
      have hlt' : i - 1 < t.dropLast.length := by simp; omega
      have hmem := List.getElem_mem hlt'
      rw [List.getElem_dropLast] at hmem
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega)] at hx
      rw [← Option.some_inj.1 hx]
      simpa using hmem
  have hnd := hP.2.1
  have pne : ∀ (i j : ℕ) (x y : V), P[i]? = some x → P[j]? = some y → i ≠ j → x ≠ y := by
    intro i j x y hx hy hij hxy; subst hxy; exact hij (nd_idx hnd hx hy)
  by_cases hfP : f ∈ P
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hfP
    have hil := lt_of_get hi
    by_cases hi0 : i = 0
    · left
      intro x hx
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
      have hkl := lt_of_get hk
      simp only [List.length_take] at hkl
      rw [List.getElem?_take, if_pos (by omega)] at hk
      rw [hi0] at hi
      by_cases hk0 : k = 0
      · left; rw [hk0, hi] at hk; exact Option.some_inj.1 hk
      · right; rw [ip_adj hP hi hk]; omega
    · by_cases hie : i = P.length - 1
      · right
        intro x hx
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
        have hkl := lt_of_get hk
        simp only [List.length_take, List.length_reverse] at hkl
        rw [List.getElem?_take, if_pos (by omega), List.getElem?_reverse (by omega)] at hk
        by_cases hk0 : k = 0
        · left
          have e : P.length - 1 - k = i := by omega
          rw [e, hi] at hk; exact Option.some_inj.1 hk
        · right; rw [ip_adj hP hi hk]; omega
      · exact absurd hfZ (hint' i f (by omega) (by omega) hi)
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Prop, ∀ j, A j ↔ ∃ x, P[j]? = some x ∧ G.Adj f x :=
    ⟨_, fun j => Iff.rfl⟩
  have getP : ∀ j, j < P.length → ∃ x, P[j]? = some x := fun j hj =>
    ⟨P[j], List.getElem?_eq_getElem hj⟩
  have memf : ∀ (j : ℕ) (y : V), P[j]? = some y → f ≠ y := fun j y hy e =>
    hfP (by rw [e]; exact mem_of_get hy)
  have hI : ∃ j, 1 ≤ j ∧ j + 2 ≤ P.length ∧ A j := by
    obtain ⟨x0, hx0⟩ := getP 0 (by omega)
    obtain ⟨xl, hxl⟩ := getP (P.length - 1) (by omega)
    have hodd : Odd (P.length - 1) := by obtain ⟨k, hk⟩ := hPe; exact ⟨k - 1, by omega⟩
    obtain ⟨p, ⟨i, hi0, hi1, hp⟩, hfp⟩ := SPGT.Tools.lemma_2_2 G hG Z hZc P hP hPZ hodd x0 xl
      (by rw [List.head?_eq_getElem?]; exact hx0) (by rw [List.getLast?_eq_getElem?]; exact hxl)
      (h0 x0 hx0) (hlast xl hxl) (noCE (by omega) hint') f hfZ
    exact ⟨i, by omega, by omega, (hA i).2 ⟨p, hp, hfp⟩⟩
  have hB : ∀ j, A j → j < P.length := fun j h => by
    obtain ⟨x, hx, -⟩ := (hA j).1 h; exact lt_of_get hx
  have hC : ∀ i j k, A i → A j → A k → i + 2 ≤ j → j + 2 ≤ k → False := by
    intro i j k hi hj hk hij hjk
    obtain ⟨xi, hxi, ai⟩ := (hA i).1 hi
    obtain ⟨xj, hxj, aj⟩ := (hA j).1 hj
    obtain ⟨xk, hxk, ak⟩ := (hA k).1 hk
    rcases claw hR hf (hPa _ (mem_of_get hxi)) (hPa _ (mem_of_get hxj)) (hPa _ (mem_of_get hxk))
      ai aj ak (pne _ _ _ _ hxi hxj (by omega)) (pne _ _ _ _ hxi hxk (by omega))
      (pne _ _ _ _ hxj hxk (by omega)) with h | h | h
    · rw [ip_adj hP hxi hxj] at h; omega
    · rw [ip_adj hP hxi hxk] at h; omega
    · rw [ip_adj hP hxj hxk] at h; omega
  have hC' : ∀ j, A j → 1 ≤ j → j + 2 ≤ P.length → A (j - 1) ∨ A (j + 1) := by
    intro j hj hj1 hj2
    by_contra hn
    obtain ⟨hn1, hn2⟩ := not_or.1 hn
    obtain ⟨xj, hxj, aj⟩ := (hA j).1 hj
    obtain ⟨y1, hy1⟩ := getP (j - 1) (by omega)
    obtain ⟨y2, hy2⟩ := getP (j + 1) (by omega)
    have a1 : G.Adj xj y1 := (ip_adj hP hxj hy1).2 (by omega)
    have a2 : G.Adj xj y2 := (ip_adj hP hxj hy2).2 (by omega)
    rcases claw hR (hPa _ (mem_of_get hxj)) (hPa _ (mem_of_get hy1)) (hPa _ (mem_of_get hy2)) hf
      a1 a2 aj.symm (pne _ _ _ _ hy1 hy2 (by omega)) (memf _ _ hy1).symm (memf _ _ hy2).symm
      with h | h | h
    · rw [ip_adj hP hy1 hy2] at h; omega
    · exact hn1 ((hA _).2 ⟨y1, hy1, h.symm⟩)
    · exact hn2 ((hA _).2 ⟨y2, hy2, h.symm⟩)
  have hD : ∀ j, A j → A (j + 1) → A (j + 2) → False := by
    intro j hj0 hj1 hj2
    obtain ⟨x0, hx0, a0⟩ := (hA _).1 hj0
    obtain ⟨x1, hx1, a1⟩ := (hA _).1 hj1
    obtain ⟨x2, hx2, a2⟩ := (hA _).1 hj2
    have e01 : G.Adj x0 x1 := (ip_adj hP hx0 hx1).2 (by omega)
    have e12 : G.Adj x1 x2 := (ip_adj hP hx1 hx2).2 (by omega)
    obtain ⟨t, hft, h0t, h1t⟩ :=
      tri hR hf (hPa _ (mem_of_get hx0)) (hPa _ (mem_of_get hx1)) a0 a1 e01
    obtain ⟨t', hft', h1t', h2t'⟩ :=
      tri hR hf (hPa _ (mem_of_get hx1)) (hPa _ (mem_of_get hx2)) a1 a2 e12
    by_cases htt : t = t'
    · rw [← htt] at h2t'
      have := adjN hR h0t h2t' (pne _ _ _ _ hx0 hx2 (by omega))
      rw [ip_adj hP hx0 hx2] at this; omega
    · exact memf _ _ hx1 (inter_eq hR htt hft hft' h1t h1t')
  have hL : ∀ a, A a → (∀ l < a, ¬ A l) → 1 ≤ a → a + 3 ≤ P.length → Odd a := by
    intro a ha hmin h1 h3
    obtain ⟨xa, hxa, hfa⟩ := (hA a).1 ha
    exact leftL hG hZc hP hPZ hfZ' hfP hfZ h0 hlast hint' hxa hfa
      (fun l y hl hy hfy => hmin l hl ((hA l).2 ⟨y, hy, hfy⟩)) h1 h3
  have hR' : ∀ b, A b → (∀ l, b < l → ¬ A l) → 2 ≤ b → b + 2 ≤ P.length → Even b := by
    intro b hb hmax h2 h3
    obtain ⟨xb, hxb, hfb⟩ := (hA b).1 hb
    exact rightR hG hZc hP hPZ hPe hfZ' hfP hfZ h0 hlast hint' hxb hfb
      (fun l y hl hy hfy => hmax l hl ((hA l).2 ⟨y, hy, hfy⟩)) h2 h3
  have hH : ∀ j k, A j → A k → j + 2 ≤ k → (∀ l, j < l → l < k → ¬ A l) → Even (k - j) := by
    intro j k hj hk hjk hgap
    obtain ⟨x, hx, hfx⟩ := (hA j).1 hj
    obtain ⟨z, hz, hfz⟩ := (hA k).1 hk
    exact holeH hG hP hfP hx hz hjk hfx hfz
      (fun l y h1 h2 hy hfy => hgap l h1 h2 ((hA l).2 ⟨y, hy, hfy⟩))
  have hHd : ∀ a, A a → A (a + 1) → 1 ≤ a → a + 3 ≤ P.length → Odd a → False := by
    intro a ha ha1 h1 h3 hOa
    obtain ⟨xa, hxa, hfa⟩ := (hA a).1 ha
    obtain ⟨xb, hxb, hfb⟩ := (hA (a + 1)).1 ha1
    have eab : G.Adj xa xb := (ip_adj hP hxa hxb).2 (by omega)
    obtain ⟨t, -, hat, hbt⟩ :=
      tri hR hf (hPa _ (mem_of_get hxa)) (hPa _ (mem_of_get hxb)) hfa hfb eab
    obtain ⟨c, htc, hch⟩ := hat
    obtain ⟨d, htd, hdh⟩ := hbt
    have hcd : c ≠ d := by
      intro e; rw [e] at hch; rw [hch] at hdh
      exact pne _ _ _ _ hxa hxb (by omega) (Option.some_inj.1 hdh)
    have nca := hint' a xa (by omega) (by omega) hxa
    have ncb := hint' (a + 1) xb (by omega) (by omega) hxb
    rcases hZ with hZY | hZt | hZd
    · have hY : ∀ x, IsCompleteTo G x Z ↔ ∀ y ∈ Q, G.Adj x y := by
        intro x; rw [hZY]
        exact ⟨fun h y hy => h y ((hQY y).2 hy), fun h y hy => h y ((hQY y).1 hy)⟩
      have s1 : IsCompleteTo G xa {y | y ∈ Q.tail} ∨ IsCompleteTo G xb {y | y ∈ Q.tail} := by
        by_contra hn
        obtain ⟨n1, n2⟩ := not_or.1 hn
        exact hcd (sat_use hR hS1 htc htd hch hdh n1 n2)
      have s2 : IsCompleteTo G xa {y | y ∈ Q.dropLast} ∨
          IsCompleteTo G xb {y | y ∈ Q.dropLast} := by
        by_contra hn
        obtain ⟨n1, n2⟩ := not_or.1 hn
        exact hcd (sat_use hR hS2 htc htd hch hdh n1 n2)
      have yc : ∀ x, IsCompleteTo G x {y | y ∈ Q.tail} →
          IsCompleteTo G x {y | y ∈ Q.dropLast} → ∀ y ∈ Q, G.Adj x y := by
        intro x h1 h2 y hy
        rcases mem_dropLast_or_last hy with h | h
        · exact h2 y h
        · exact h1 y (last_mem_tail hQ2 h)
      have nca' : ¬ ∀ y ∈ Q, G.Adj xa y := fun h => nca ((hY xa).2 h)
      have ncb' : ¬ ∀ y ∈ Q, G.Adj xb y := fun h => ncb ((hY xb).2 h)
      have h0' : ∀ x, P[0]? = some x → ∀ y ∈ Q, G.Adj x y := fun x hx => (hY x).1 (h0 x hx)
      have hl' : ∀ x, P[P.length - 1]? = some x → ∀ y ∈ Q, G.Adj x y :=
        fun x hx => (hY x).1 (hlast x hx)
      have hi' : ∀ i x, 0 < i → i + 1 < P.length → P[i]? = some x → ¬ ∀ y ∈ Q, G.Adj x y :=
        fun i x h1 h2 hx h => hint' i x h1 h2 hx ((hY x).2 h)
      rcases s1 with t1 | t1
      · have d2 : IsCompleteTo G xb {y | y ∈ Q.dropLast} := by
          rcases s2 with d | d
          · exact absurd (yc xa t1 d) nca'
          · exact d
        exact hard hG hQ hQ3 heven hP hPQ hPe h0' hl' hi' hxa hxb h1 h3 hOa t1 d2
      · have d2 : IsCompleteTo G xa {y | y ∈ Q.dropLast} := by
          rcases s2 with d | d
          · exact d
          · exact absurd (yc xb t1 d) ncb'
        have hQr3 : 3 ≤ Q.reverse.length := by simpa using hQ3
        have hQre : Even (Q.reverse.length - 1) := by simpa using heven
        exact hard hG (ip_rev hQ) hQr3 hQre hP
          (fun v hv h => hPQ v hv (List.mem_reverse.1 h)) hPe
          (fun x hx y hy => h0' x hx y (List.mem_reverse.1 hy))
          (fun x hx y hy => hl' x hx y (List.mem_reverse.1 hy))
          (fun i x h1 h2 hx h => hi' i x h1 h2 hx (fun y hy => h y (List.mem_reverse.2 hy)))
          hxa hxb h1 h3 hOa
          (fun y hy => d2 y (by rw [List.tail_reverse, List.mem_reverse] at hy; exact hy))
          (fun y hy => t1 y (by rw [List.dropLast_reverse, List.mem_reverse] at hy; exact hy))
    · rw [hZt] at nca ncb
      exact hcd (sat_use hR hS1 htc htd hch hdh nca ncb)
    · rw [hZd] at nca ncb
      exact hcd (sat_use hR hS2 htc htd hch hdh nca ncb)
  rcases core_comb P.length hPe hP4 A hI hB hC hC' hD hL hR' hH hHd with ⟨a0, a1⟩ | ⟨a0, a1⟩
  · left
    intro x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
    have hkl := lt_of_get hk
    simp only [List.length_take] at hkl
    rw [List.getElem?_take, if_pos (by omega)] at hk
    have hAk : A k := by
      rcases (by omega : k = 0 ∨ k = 1) with e | e <;> rw [e]
      · exact a0
      · exact a1
    obtain ⟨y, hy, hfy⟩ := (hA k).1 hAk
    rw [hk] at hy; rw [Option.some_inj.1 hy]; exact Or.inr hfy
  · right
    intro x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
    have hkl := lt_of_get hk
    simp only [List.length_take, List.length_reverse] at hkl
    rw [List.getElem?_take, if_pos (by omega), List.getElem?_reverse (by omega)] at hk
    have hAk : A (P.length - 1 - k) := by
      rcases (by omega : P.length - 1 - k = P.length - 2 ∨ P.length - 1 - k = P.length - 1)
        with e | e <;> rw [e]
      · exact a0
      · exact a1
    obtain ⟨y, hy, hfy⟩ := (hA _).1 hAk
    rw [hk] at hy; rw [Option.some_inj.1 hy]; exact Or.inr hfy
