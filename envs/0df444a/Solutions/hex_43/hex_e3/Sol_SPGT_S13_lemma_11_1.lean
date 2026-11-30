-- Prove2me | solution 1 for SPGT.S13.lemma_11_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:56:07.456894+00:00
-- url     : https://prove2.me/submissions/d469833f-ffcc-41fa-9dd1-c3ded9bee737

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_a4.hex_fe.Thm_SPGT_Tools_lemma_2_4
import Theorems.hex_aa.hex_95.Thm_SPGT_S10_lemma_10_4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
theorem infix_of_get {α : Type*} {l : List α} {t : ℕ} {x y : α} (hx : l[t]? = some x)
    (hy : l[t + 1]? = some y) : [x, y] <:+: l := by
  have h : (l.drop t).take 2 = [x, y] := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_take, List.getElem?_drop]
    rcases n with _ | _ | n
    · simpa using hx
    · simpa [Nat.add_comm] using hy
    · simp
  rw [← h]
  exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
def trk {n : ℕ} (R : Fin 4 → Fin 4 → List (Fin n)) (u v : Fin 4) : List (Fin n) :=
  if u < v then R u v else if v < u then (R v u).reverse else []
theorem trk_of_lt {n : ℕ} (R : Fin 4 → Fin 4 → List (Fin n)) {u v : Fin 4} (h : u < v) :
    trk R u v = R u v := by simp [trk, h]
theorem trk_of_gt {n : ℕ} (R : Fin 4 → Fin 4 → List (Fin n)) {u v : Fin 4} (h : v < u) :
    trk R u v = (R v u).reverse := by simp [trk, h, not_lt.2 h.le]
theorem mem_trk {n : ℕ} (R : Fin 4 → Fin 4 → List (Fin n)) {u v : Fin 4} (h : u ≠ v) (x : Fin n) :
    x ∈ trk R u v ↔ x ∈ R (min u v) (max u v) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [trk_of_lt R h, min_eq_left h.le, max_eq_right h.le]
  · rw [trk_of_gt R h, min_eq_right h.le, max_eq_left h.le, List.mem_reverse]
theorem subdiv_of_K4 {n : ℕ} (H : SimpleGraph (Fin n)) (br : Fin 4 → Fin n)
    (R : Fin 4 → Fin 4 → List (Fin n)) (h : SPGT.IsK4Subdivision H br R) :
    OddPrism.IsSubdivision OddPrism.K4 H := by
  obtain ⟨hinj, hR, hcov, hbr, hdisj, hadj⟩ := h
  have chain : ∀ i j, i < j → (R i j).IsChain H.Adj := by
    intro i j hij
    rw [List.isChain_iff_getElem]
    intro t ht
    exact (hadj _ _).2 ⟨i, j, hij, t, ht, Or.inl ⟨by simp, by simp⟩⟩
  refine ⟨⟨br, hinj⟩, trk R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have huv : u ≠ v := huv
    rcases lt_or_gt_of_ne huv with h | h
    · rw [trk_of_gt R h, trk_of_lt R h]
    · rw [trk_of_gt R h, trk_of_lt R h, List.reverse_reverse]
  · intro u v huv
    have huv : u ≠ v := huv
    rcases lt_or_gt_of_ne huv with h | h
    · rw [trk_of_lt R h]
      obtain ⟨_, hnd, h1, h2⟩ := hR u v h
      exact ⟨h1, h2, hnd, chain u v h⟩
    · rw [trk_of_gt R h]
      obtain ⟨_, hnd, h1, h2⟩ := hR v u h
      refine ⟨by rw [List.head?_reverse]; exact h2, by rw [List.getLast?_reverse]; exact h1,
        List.nodup_reverse.2 hnd, ?_⟩
      rw [List.isChain_reverse]
      exact (chain v u h).imp (fun a b hab => hab.symm)
  · intro u v huv x hx hxu hxv
    have huv : u ≠ v := huv
    rw [mem_trk R huv] at hx
    rintro ⟨k, rfl⟩
    have hlt : min u v < max u v := by
      rcases lt_or_gt_of_ne huv with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    rcases hbr _ _ hlt k hx with hk | hk
    · rcases min_choice u v with hm | hm <;> rw [hm] at hk <;> subst hk
      · exact hxu rfl
      · exact hxv rfl
    · rcases max_choice u v with hm | hm <;> rw [hm] at hk <;> subst hk
      · exact hxu rfl
      · exact hxv rfl
  · intro u v u' v' huv hu'v' hne x hx hx'
    have huv : u ≠ v := huv
    have hu'v' : u' ≠ v' := hu'v'
    rw [mem_trk R huv] at hx
    rw [mem_trk R hu'v'] at hx'
    have hlt : ∀ a b : Fin 4, a ≠ b → min a b < max a b := by
      intro a b hab
      rcases lt_or_gt_of_ne hab with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have hne' : (min u v, max u v) ≠ (min u' v', max u' v') := by
      intro heq
      apply hne
      simp only [Prod.mk.injEq] at heq
      rcases le_total u v with h1 | h1 <;> rcases le_total u' v' with h2 | h2 <;>
        simp_all [min_eq_left, min_eq_right, max_eq_left, max_eq_right, Sym2.eq_swap]
    obtain ⟨m, hm⟩ := hdisj _ _ _ _ (hlt u v huv) (hlt u' v' hu'v') hne' x hx hx'
    exact ⟨m, hm.symm⟩
  · intro x
    obtain ⟨i, j, hij, hx⟩ := hcov x
    refine Or.inr ⟨i, j, hij.ne, ?_⟩
    rw [trk_of_lt R hij]; exact hx
  · intro x y hxy
    obtain ⟨i, j, hij, t, ht, hc⟩ := (hadj x y).1 hxy
    rcases hc with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨i, j, hij.ne, by rw [trk_of_lt R hij]; exact infix_of_get hx hy⟩
    · refine ⟨j, i, hij.ne', ?_⟩
      rw [trk_of_gt R hij]
      have hl : t + 1 < (R i j).length := ht
      apply infix_of_get (t := (R i j).length - 1 - (t + 1))
      · rw [List.getElem?_reverse (by omega)]
        convert hx using 2; omega
      · rw [List.getElem?_reverse (by omega)]
        convert hy using 2; omega
theorem appearsIn_of_appearsK4 {V : Type*} (G : SimpleGraph V) (h : SPGT.AppearsK4 G) :
    OddPrism.AppearsIn OddPrism.K4 G := by
  obtain ⟨n, H, br, R, hs, hb, he⟩ := h
  exact ⟨n, H, subdiv_of_K4 H br R hs, hb, he⟩
theorem not_nd_of_not_appearsIn {V : Type*} (G : SimpleGraph V) (h : ¬ OddPrism.AppearsIn OddPrism.K4 G) :
    ¬ SPGT.AppearsK4Nondegenerate G := by
  rintro ⟨n, H, br, R, hs, hb, _, he⟩
  exact h (appearsIn_of_appearsK4 G ⟨n, H, br, R, hs, hb, he⟩)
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
theorem conn_of_ip {G : SimpleGraph V} {L : List V} (hL : Main.IsInducedPath G L) :
    Main.IsConnectedSet G {x | x ∈ L} := by
  have h0 : 0 < L.length := List.length_pos_iff.2 hL.1
  have key : ∀ i (hi : i < L.length), (G.induce {x | x ∈ L}).Reachable
      ⟨L[0], List.getElem_mem h0⟩ ⟨L[i], List.getElem_mem hi⟩ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.induce_adj]
      exact (ip_adj hL (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)).2 (Or.inl rfl)
  intro u hu w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  exact (key i hi).symm.trans (key j hj)
theorem first_hit {P : List V} {T : Set V} {v w : V} (hv : P.head? = some v) (hvT : v ∉ T)
    (hw : w ∈ P) (hwT : w ∈ T) :
    ∃ k, 0 < k ∧ k < P.length ∧ (∀ x ∈ P.take k, x ∉ T) ∧ ∃ x, P[k]? = some x ∧ x ∈ T := by
  classical
  have hex : ∃ k : ℕ, ∃ x : V, P[k]? = some x ∧ x ∈ T := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨i, _, List.getElem?_eq_getElem hi, hwT⟩
  set k := Nat.find hex with hkdef
  obtain ⟨x, hx, hxT⟩ := Nat.find_spec hex
  refine ⟨k, ?_, lt_of_get hx, ?_, x, hx, hxT⟩
  · rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      rw [hkdef] at h
      rw [h, ← List.head?_eq_getElem?, hv] at hx
      cases hx; exact hvT hxT
    · exact h
  · intro y hy hyT
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hy
    rw [List.getElem?_take] at hp
    split_ifs at hp with h1
    exact Nat.find_min hex h1 ⟨y, hp, hyT⟩
theorem fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption
end basics
section strip
variable {V : Type*} {G : SimpleGraph V} {A C B : Set V}
theorem rung_cls {r : List V} (hr : OddPrism.IsRung G A C B r) {a b : V}
    (ha : r.head? = some a) (hb : r.getLast? = some b) :
    Main.IsInducedPath G r ∧ a ∈ A ∧ b ∈ B ∧ ∀ y ∈ r, y = a ∨ y = b ∨ y ∈ C := by
  obtain ⟨hip, a', b', ha', hb', haA, hbB, hC⟩ := hr
  rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'
  refine ⟨hip, haA, hbB, fun y hy => ?_⟩
  by_cases h1 : y = a
  · exact Or.inl h1
  by_cases h2 : y = b
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (hC y hy h1 h2))
theorem rung_mem (hS : OddPrism.IsStepConnected G A C B) {r : List V}
    (hr : OddPrism.IsRung G A C B r) {a b : V}
    (ha : r.head? = some a) (hb : r.getLast? = some b) {y : V} (hy : y ∈ r) :
    (y ∈ A ↔ y = a) ∧ (y ∈ B ↔ y = b) ∧ y ∈ A ∪ B ∪ C := by
  obtain ⟨hAB, hAC, hBC, -⟩ := hS.1
  obtain ⟨-, haA, hbB, hc⟩ := rung_cls hr ha hb
  rcases hc y hy with h | h | h
  · subst h
    exact ⟨⟨fun _ => rfl, fun _ => haA⟩, ⟨fun h => absurd h (Set.disjoint_left.1 hAB haA),
      fun h => absurd (h ▸ hbB) (Set.disjoint_left.1 hAB haA)⟩, Or.inl (Or.inl haA)⟩
  · subst h
    exact ⟨⟨fun h => absurd hbB (Set.disjoint_left.1 hAB h),
      fun h => absurd hbB (Set.disjoint_left.1 hAB (h ▸ haA))⟩, ⟨fun _ => rfl, fun _ => hbB⟩,
      Or.inl (Or.inr hbB)⟩
  · refine ⟨⟨fun h' => absurd h (Set.disjoint_left.1 hAC h'), fun h' => ?_⟩,
      ⟨fun h' => absurd h (Set.disjoint_left.1 hBC h'), fun h' => ?_⟩, Or.inr h⟩
    · subst h'; exact absurd h (Set.disjoint_left.1 hAC haA)
    · subst h'; exact absurd h (Set.disjoint_left.1 hBC hbB)
theorem step_symm {r1 r2 : List V} (h : OddPrism.IsStep G A C B r1 r2) :
    OddPrism.IsStep G A C B r2 r1 := by
  obtain ⟨h1, h2, hd, ha⟩ := h
  refine ⟨h2, h1, fun x hx hx' => hd x hx' hx, fun x hx y hy => ?_⟩
  rw [G.adj_comm, ha y hy x hx]
  tauto
theorem rung_ends {r : List V} (hr : OddPrism.IsRung G A C B r) :
    ∃ a b, r.head? = some a ∧ r.getLast? = some b := by
  obtain ⟨-, a, b, ha, hb, -⟩ := hr
  exact ⟨a, b, ha, hb⟩
theorem step_adj (hS : OddPrism.IsStepConnected G A C B) {r1 r2 : List V}
    (h : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2) {x y : V} (hx : x ∈ r1)
    (hy : y ∈ r2) : G.Adj x y ↔ (x = a1 ∧ y = a2) ∨ (x = b1 ∧ y = b2) := by
  rw [h.2.2.2 x hx y hy, ha1, hb1, ha2, hb2]
  simp only [Option.some.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
theorem ban_facts {r : List V} (hr : OddPrism.IsBanister G A C B r) {a b : V}
    (ha : r.head? = some a) (hb : r.getLast? = some b) :
    Main.IsInducedPath G r ∧ (∀ x ∈ r, x ∉ A ∪ B ∪ C) ∧ OddPrism.IsLeftStar G A C B a ∧
      OddPrism.IsRightStar G A C B b ∧
      ∀ x ∈ r, x ≠ a → x ≠ b → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s := by
  obtain ⟨hip, hout, a', b', ha', hb', hl, hrr, hint⟩ := hr
  rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'
  exact ⟨hip, hout, hl, hrr, hint⟩
theorem ban_ne (hS : OddPrism.IsStepConnected G A C B) {a b : V}
    (hl : OddPrism.IsLeftStar G A C B a) (hr : OddPrism.IsRightStar G A C B b) : a ≠ b := by
  obtain ⟨-, -, -, -, ⟨y, hy⟩, -⟩ := hS.1
  rintro rfl
  exact hl.2.2 y (Or.inl hy) (hr.2.1 y hy)
theorem ban_rung_adj (hS : OddPrism.IsStepConnected G A C B) {r0 r : List V}
    (hr0 : OddPrism.IsBanister G A C B r0) {a0 b0 : V}
    (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    (hr : OddPrism.IsRung G A C B r) {a b : V} (ha : r.head? = some a) (hb : r.getLast? = some b)
    {x y : V} (hx : x ∈ r0) (hy : y ∈ r) :
    G.Adj x y ↔ (x = a0 ∧ y = a) ∨ (x = b0 ∧ y = b) := by
  obtain ⟨-, hout, hl, hrr, hint⟩ := ban_facts hr0 ha0 hb0
  have hne := ban_ne hS hl hrr
  obtain ⟨hyA, hyB, hyS⟩ := rung_mem hS hr ha hb hy
  by_cases h1 : x = a0
  · subst h1
    have : G.Adj x y ↔ y ∈ A := by
      constructor
      · intro h
        rcases hyS with (h' | h') | h'
        · exact h'
        · exact absurd h (hl.2.2 y (Or.inl h'))
        · exact absurd h (hl.2.2 y (Or.inr h'))
      · exact fun h => hl.2.1 y h
    rw [this, hyA]
    constructor
    · exact fun h => Or.inl ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h hne
  by_cases h2 : x = b0
  · subst h2
    have : G.Adj x y ↔ y ∈ B := by
      constructor
      · intro h
        rcases hyS with (h' | h') | h'
        · exact absurd h (hrr.2.2 y (Or.inl h'))
        · exact h'
        · exact absurd h (hrr.2.2 y (Or.inr h'))
      · exact fun h => hrr.2.1 y h
    rw [this, hyB]
    constructor
    · exact fun h => Or.inr ⟨rfl, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h.symm hne
      · exact h
  · constructor
    · intro h; exact absurd h (hint x hx h1 h2 y hyS)
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h h1
      · exact absurd h h2
theorem prism_of (hS : OddPrism.IsStepConnected G A C B) {r0 r1 r2 : List V}
    (hr0 : OddPrism.IsBanister G A C B r0) {a0 b0 : V}
    (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2) :
    SPGT.IsPrism G ![r0, r1, r2] := by
  obtain ⟨hip0, hout, hl, hrr, hint⟩ := ban_facts hr0 ha0 hb0
  have hne := ban_ne hS hl hrr
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  obtain ⟨hAB, -⟩ := hS.1
  have n1 : a1 ≠ b1 := fun h => Set.disjoint_left.1 hAB ha1A (h ▸ hb1B)
  have n2 : a2 ≠ b2 := fun h => Set.disjoint_left.1 hAB ha2A (h ▸ hb2B)
  have m1 : ∀ x ∈ r1, x ∉ r0 := fun x hx hx0 =>
    hout x hx0 (rung_mem hS hst.1 ha1 hb1 hx).2.2
  have m2 : ∀ x ∈ r2, x ∉ r0 := fun x hx hx0 =>
    hout x hx0 (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  have c01 := fun {x y : V} (hx : x ∈ r0) (hy : y ∈ r1) =>
    ban_rung_adj hS hr0 ha0 hb0 hst.1 ha1 hb1 hx hy
  have c02 := fun {x y : V} (hx : x ∈ r0) (hy : y ∈ r2) =>
    ban_rung_adj hS hr0 ha0 hb0 hst.2.1 ha2 hb2 hx hy
  have c12 := fun {x y : V} (hx : x ∈ r1) (hy : y ∈ r2) =>
    step_adj hS hst ha1 hb1 ha2 hb2 hx hy
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨hip0, two_le_of_ne ha0 hb0 hne⟩
    · exact ⟨hip1, two_le_of_ne ha1 hb1 n1⟩
    · exact ⟨hip2, two_le_of_ne ha2 hb2 n2⟩
  · intro i j hij x hx hx'
    fin_cases i <;> fin_cases j <;> simp at hij hx hx'
    · exact m1 x hx' hx
    · exact m2 x hx' hx
    · exact m1 x hx hx'
    · exact hst.2.2.1 x hx hx'
    · exact m2 x hx hx'
    · exact hst.2.2.1 x hx' hx
  · intro i j hij x hx y hy
    fin_cases i <;> fin_cases j <;> simp at hij hx hy ⊢ <;>
      simp only [ha0, hb0, ha1, hb1, ha2, hb2, Option.some.injEq]
    · rw [c01 hx hy]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
    · rw [c02 hx hy]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
    · rw [G.adj_comm, c01 hy hx]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
    · rw [c12 hx hy]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
    · rw [G.adj_comm, c02 hy hx]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
    · rw [G.adj_comm, c12 hy hx]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
end strip
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
section l11
variable {V : Type*}
theorem last_tail {v b : V} {P : List V} (h : (v :: P).getLast? = some b) (hne : P ≠ []) :
    P.getLast? = some b := by
  obtain ⟨x, P'', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.getLast?_cons_cons] at h; exact h
theorem l24 [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : Main.IsBerge G) (v : V)
    (Q0 Q1 Q2 : List V) (h0 h1 h2 : V)
    (p0 : Main.IsInducedPath G Q0) (p1 : Main.IsInducedPath G Q1) (p2 : Main.IsInducedPath G Q2)
    (e0 : Q0.head? = some h0) (e1 : Q1.head? = some h1) (e2 : Q2.head? = some h2)
    (d01 : ∀ x ∈ Q0, x ∉ Q1) (d02 : ∀ x ∈ Q0, x ∉ Q2) (d12 : ∀ x ∈ Q1, x ∉ Q2)
    (c01 : ∀ x ∈ Q0, ∀ y ∈ Q1, (G.Adj x y ↔ x = h0 ∧ y = h1))
    (c02 : ∀ x ∈ Q0, ∀ y ∈ Q2, (G.Adj x y ↔ x = h0 ∧ y = h2))
    (c12 : ∀ x ∈ Q1, ∀ y ∈ Q2, (G.Adj x y ↔ x = h1 ∧ y = h2))
    (v0 : ∃ x ∈ Q0, G.Adj v x) (v1 : ∃ x ∈ Q1, G.Adj v x) (v2 : ∃ x ∈ Q2, G.Adj v x) :
    (G.Adj v h0 ∧ G.Adj v h1) ∨ (G.Adj v h0 ∧ G.Adj v h2) ∨ (G.Adj v h1 ∧ G.Adj v h2) := by
  have := SPGT.Tools.lemma_2_4 G hG v ![h0, h1, h2] ![Q0, Q1, Q2]
    (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption)
    (by
      intro i j hij x hx hx'
      fin_cases i <;> fin_cases j <;> simp at hij hx hx'
      · exact d01 x hx hx'
      · exact d02 x hx hx'
      · exact d01 x hx' hx
      · exact d12 x hx hx'
      · exact d02 x hx' hx
      · exact d12 x hx' hx)
    (by
      intro i j hij x hx y hy
      fin_cases i <;> fin_cases j <;> simp at hij hx hy ⊢
      · exact c01 x hx y hy
      · exact c02 x hx y hy
      · rw [G.adj_comm, c01 y hy x hx, and_comm]
      · exact c12 x hx y hy
      · rw [G.adj_comm, c02 y hy x hx, and_comm]
      · rw [G.adj_comm, c12 y hy x hx, and_comm])
    (by intro i; fin_cases i <;> assumption)
  obtain ⟨i, j, hij, hi, hj⟩ := this
  fin_cases i <;> fin_cases j <;> simp at hij hi hj ⊢ <;> tauto
variable {G : SimpleGraph V} {A C B : Set V}
theorem rstar_rung_adj (hS : OddPrism.IsStepConnected G A C B) {b0 : V}
    (hb : OddPrism.IsRightStar G A C B b0) {r : List V} (hr : OddPrism.IsRung G A C B r)
    {a b : V} (ha : r.head? = some a) (hbl : r.getLast? = some b) {y : V} (hy : y ∈ r) :
    G.Adj b0 y ↔ y = b := by
  obtain ⟨hyA, hyB, hyS⟩ := rung_mem hS hr ha hbl hy
  rw [← hyB]
  constructor
  · intro h
    rcases hyS with (h' | h') | h'
    · exact absurd h (hb.2.2 y (Or.inl h'))
    · exact h'
    · exact absurd h (hb.2.2 y (Or.inr h'))
  · exact fun h => hb.2.1 y h
theorem lstar_rung_adj (hS : OddPrism.IsStepConnected G A C B) {a0 : V}
    (hl : OddPrism.IsLeftStar G A C B a0) {r : List V} (hr : OddPrism.IsRung G A C B r)
    {a b : V} (ha : r.head? = some a) (hbl : r.getLast? = some b) {y : V} (hy : y ∈ r) :
    G.Adj a0 y ↔ y = a := by
  obtain ⟨hyA, hyB, hyS⟩ := rung_mem hS hr ha hbl hy
  rw [← hyA]
  constructor
  · intro h
    rcases hyS with (h' | h') | h'
    · exact h'
    · exact absurd h (hl.2.2 y (Or.inl h'))
    · exact absurd h (hl.2.2 y (Or.inr h'))
  · exact fun h => hl.2.1 y h
theorem link_b [Fintype V] [DecidableEq V] (hG : Main.IsBerge G)
    (hS : OddPrism.IsStepConnected G A C B) {b0 : V} (hb0 : OddPrism.IsRightStar G A C B b0)
    {v : V} {P : List V} (hP : Main.IsInducedPath G P) (hPv : P.head? = some v)
    (hPb : P.getLast? = some b0) (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) (hvb0 : v ≠ b0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    (h1 : ∃ y ∈ r1, y ≠ a1 ∧ G.Adj v y) (h2 : ∃ y ∈ r2, G.Adj v y) :
    (G.Adj v b0 ∧ G.Adj v b1) ∨ (G.Adj v b0 ∧ G.Adj v b2) ∨ (G.Adj v b1 ∧ G.Adj v b2) := by
  obtain ⟨hAB, -⟩ := hS.1
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  cases P with
  | nil => simp at hPv
  | cons w P' =>
  simp only [List.head?_cons, Option.some.injEq] at hPv
  subst w
  cases r1 with
  | nil => simp at ha1
  | cons w1 r1' =>
  simp only [List.head?_cons, Option.some.injEq] at ha1
  subst w1
  have hP'ne : P' ≠ [] := by rintro rfl; simp at hPb; exact hvb0 hPb
  have hr1ne : r1' ≠ [] := by
    rintro rfl; simp at hb1; subst hb1; exact Set.disjoint_left.1 hAB ha1A hb1B
  have hvP' : v ∉ P' := (List.nodup_cons.1 hP.2.1).1
  have ha1r : a1 ∉ r1' := (List.nodup_cons.1 hip1.2.1).1
  have hPb' := last_tail hPb hP'ne
  have hb1' := last_tail hb1 hr1ne
  have hS1 : ∀ x ∈ r1', x ∈ A ∪ B ∪ C := fun x hx =>
    (rung_mem hS hst.1 rfl hb1 (List.mem_cons_of_mem _ hx)).2.2
  have hS2 : ∀ x ∈ r2, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  have hPo : ∀ x ∈ P', x ∉ A ∪ B ∪ C := fun x hx => hPout x (List.mem_cons_of_mem _ hx)
  have cP : ∀ x ∈ P', x ≠ b0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s := fun x hx hxb =>
    hPint x (List.mem_cons_of_mem _ hx) (fun h => hvP' (h ▸ hx)) hxb
  refine l24 G hG v P'.reverse r1'.reverse r2.reverse b0 b1 b2 (ip_rev (ip_tail hP hP'ne))
    (ip_rev (ip_tail hip1 hr1ne)) (ip_rev hip2) (by rw [List.head?_reverse]; exact hPb')
    (by rw [List.head?_reverse]; exact hb1') (by rw [List.head?_reverse]; exact hb2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx hx'; rw [List.mem_reverse] at hx hx'; exact hPo x hx (hS1 x hx')
  · intro x hx hx'; rw [List.mem_reverse] at hx hx'; exact hPo x hx (hS2 x hx')
  · intro x hx hx'; rw [List.mem_reverse] at hx hx'
    exact hst.2.2.1 x (List.mem_cons_of_mem _ hx) hx'
  · intro x hx y hy; rw [List.mem_reverse] at hx hy
    by_cases hxb : x = b0
    · subst hxb
      rw [rstar_rung_adj hS hb0 hst.1 rfl hb1 (List.mem_cons_of_mem _ hy)]; simp
    · constructor
      · intro h; exact absurd h (cP x hx hxb y (hS1 y hy))
      · rintro ⟨h, -⟩; exact absurd h hxb
  · intro x hx y hy; rw [List.mem_reverse] at hx hy
    by_cases hxb : x = b0
    · subst hxb
      rw [rstar_rung_adj hS hb0 hst.2.1 ha2 hb2 hy]; simp
    · constructor
      · intro h; exact absurd h (cP x hx hxb y (hS2 y hy))
      · rintro ⟨h, -⟩; exact absurd h hxb
  · intro x hx y hy; rw [List.mem_reverse] at hx hy
    rw [step_adj hS hst rfl hb1 ha2 hb2 (List.mem_cons_of_mem _ hx) hy]
    constructor
    · rintro (⟨h, -⟩ | h)
      · exact absurd (h ▸ hx) ha1r
      · exact h
    · exact Or.inr
  · obtain ⟨x, hx⟩ := List.exists_cons_of_ne_nil hP'ne
    obtain ⟨P'', rfl⟩ := hx
    exact ⟨x, by simp, ip_head_adj hP rfl⟩
  · obtain ⟨y, hy, hya, hvy⟩ := h1
    rcases List.mem_cons.1 hy with h | h
    · exact absurd h hya
    · exact ⟨y, List.mem_reverse.2 h, hvy⟩
  · obtain ⟨y, hy, hvy⟩ := h2
    exact ⟨y, List.mem_reverse.2 hy, hvy⟩
theorem claimA [Fintype V] [DecidableEq V] (hG : Main.IsBerge G)
    (hnd : ¬ SPGT.AppearsK4Nondegenerate G)
    (hS : OddPrism.IsStepConnected G A C B) {r0 : List V} (hr0 : OddPrism.IsBanister G A C B r0)
    {a0 b0 : V} (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    {v : V} (hvB : ∀ x ∈ B, ¬ G.Adj v x)
    {P : List V} (hP : Main.IsInducedPath G P) (hPv : P.head? = some v)
    (hPb : P.getLast? = some b0) (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C ∧ x ≠ a0)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) (hvr0 : v ∉ r0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    (h1 : ∃ y ∈ r1, G.Adj v y) : ∃ y ∈ r2, G.Adj v y := by
  by_contra hno
  push Not at hno
  obtain ⟨hip0, hout0, hl0, hrs0, hint0⟩ := ban_facts hr0 ha0 hb0
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  have hS1 : ∀ x ∈ r1, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.1 ha1 hb1 hx).2.2
  have hS2 : ∀ x ∈ r2, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  obtain ⟨k, hk0, hkl, htake, x, hx, hxr0⟩ :=
    first_hit (T := {x | x ∈ r0}) hPv hvr0 (List.mem_of_getLast? hPb) (List.mem_of_getLast? hb0)
  set F : Set V := {x | x ∈ P.take k} with hFdef
  have hFP : ∀ f ∈ F, f ∈ P := fun f hf => List.mem_of_mem_take hf
  have hFr0 : ∀ f ∈ F, f ∉ r0 := fun f hf => htake f hf
  have hFS : ∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, G.Adj f s → f = v := by
    intro f hf s hs h
    by_contra hfv
    exact hPint f (hFP f hf) hfv (fun h' => hFr0 f hf (h' ▸ List.mem_of_getLast? hb0)) s hs h
  have hFB : ∀ f ∈ F, ∀ s ∈ B, ¬ G.Adj f s := by
    intro f hf s hs h
    have := hFS f hf s (Or.inl (Or.inr hs)) h
    subst this; exact hvB s hs h
  have hvF : v ∈ F := by
    show v ∈ P.take k
    rw [List.mem_iff_getElem?]
    exact ⟨0, by rw [List.getElem?_take, if_pos hk0, ← List.head?_eq_getElem?, hPv]⟩
  have hK := prism_of hS hr0 ha0 hb0 hst ha1 hb1 ha2 hb2
  have haK : ∀ i, (![r0, r1, r2] i).head? = some (![a0, a1, a2] i) := by
    intro i; fin_cases i <;> simpa
  have hbK : ∀ i, (![r0, r1, r2] i).getLast? = some (![b0, b1, b2] i) := by
    intro i; fin_cases i <;> simpa
  have hFK : ∀ f ∈ F, f ∉ S10.pverts ![r0, r1, r2] := by
    rintro f hf ⟨i, hi⟩
    fin_cases i <;> simp at hi
    · exact hFr0 f hf hi
    · exact (hPout f (hFP f hf)).1 (hS1 f hi)
    · exact (hPout f (hFP f hf)).1 (hS2 f hi)
  have hFc : Main.IsConnectedSet G F := conn_of_ip (ip_take hP hk0)
  have hmaj : ∀ f ∈ F, ¬ S10.IsMajor G ![a0, a1, a2] ![b0, b1, b2] f := by
    rintro f hf ⟨-, i, j, hij, hi, hj⟩
    have n1 := hFB f hf b1 hb1B
    have n2 := hFB f hf b2 hb2B
    fin_cases i <;> fin_cases j <;> simp at hij hi hj <;> tauto
  have d01 : ∀ y ∈ r0, y ∉ r1 := fun y hy hy' => hout0 y hy (hS1 y hy')
  have d02 : ∀ y ∈ r0, y ∉ r2 := fun y hy hy' => hout0 y hy (hS2 y hy')
  have d12 : ∀ y ∈ r1, y ∉ r2 := hst.2.2.1
  have hxatt : x ∈ S10.attach G (S10.pverts ![r0, r1, r2]) F := by
    refine ⟨⟨0, by simpa using hxr0⟩, ?_⟩
    obtain ⟨z, hz⟩ : ∃ z, P[k - 1]? = some z :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨z, ?_, (ip_adj hP hz hx).2 (Or.inl (by omega))⟩
    show z ∈ P.take k
    rw [List.mem_iff_getElem?]
    exact ⟨k - 1, by rw [List.getElem?_take, if_pos (by omega)]; exact hz⟩
  have hxa0 : x ≠ a0 := (hPout x (mem_of_get hx)).2
  obtain ⟨y1, hy1, hvy1⟩ := h1
  have hy1b : y1 ≠ b1 := by rintro rfl; exact hvB _ hb1B hvy1
  have hyatt : y1 ∈ S10.attach G (S10.pverts ![r0, r1, r2]) F :=
    ⟨⟨1, by simpa using hy1⟩, v, hvF, hvy1⟩
  have hloc : ¬ S10.IsLocal ![r0, r1, r2] ![a0, a1, a2] ![b0, b1, b2]
      (S10.attach G (S10.pverts ![r0, r1, r2]) F) := by
    rintro (⟨i, hi⟩ | hA | hB)
    · fin_cases i
      · exact d01 y1 (by simpa using hi hyatt) hy1
      · exact d01 x hxr0 (by simpa using hi hxatt)
      · exact d02 x hxr0 (by simpa using hi hxatt)
    · obtain ⟨j, hj⟩ := hA hxatt
      fin_cases j <;> simp at hj
      · exact hxa0 hj.symm
      · exact d01 x hxr0 (hj ▸ List.mem_of_mem_head? ha1)
      · exact d02 x hxr0 (hj ▸ List.mem_of_mem_head? ha2)
    · obtain ⟨j, hj⟩ := hB hyatt
      fin_cases j <;> simp at hj
      · exact d01 y1 (hj ▸ List.mem_of_getLast? hb0) hy1
      · exact hy1b hj.symm
      · exact d12 y1 hy1 (hj ▸ List.mem_of_getLast? hb2)
  have hl : ∀ z ∈ S10.attach G (S10.pverts ![r0, r1, r2]) F, z ∉ ![r0, r1, r2] 2 := by
    rintro z ⟨-, f, hf, hfz⟩ hz
    simp at hz
    have := hFS f hf z (hS2 z hz) hfz
    subst this
    exact hno z hz hfz
  obtain ⟨-, heq⟩ := SPGT.S10.lemma_10_4 G hG ![r0, r1, r2] ![a0, a1, a2] ![b0, b1, b2] hK haK hbK
    hnd F hFK hFc (fun _ => hmaj) hloc 2 hl
  have hb1att : b1 ∈ S10.attach G (S10.pverts ![r0, r1, r2]) F := by
    rw [heq]; exact ⟨1, by decide, Or.inr rfl⟩
  obtain ⟨-, f, hf, hfb⟩ := hb1att
  exact hFB f hf b1 hb1B hfb
end l11
end SPGT.S13CL
namespace SPGT.S13CL
open StrongPerfectGraph
section m111
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem claim1 (hG : Main.IsBerge G) (hnd : ¬ SPGT.AppearsK4Nondegenerate G)
    (hS : OddPrism.IsStepConnected G A C B) {r0 : List V} (hr0 : OddPrism.IsBanister G A C B r0)
    {a0 b0 : V} (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    {v : V} (hvB : ∀ x ∈ B, ¬ G.Adj v x)
    {P : List V} (hP : Main.IsInducedPath G P) (hPv : P.head? = some v)
    (hPb : P.getLast? = some b0) (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C ∧ x ≠ a0)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) (hvr0 : v ∉ r0)
    (hvb0 : v ≠ b0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    (h1 : ∃ y ∈ r1, G.Adj v y) :
    G.Adj v a1 ∧ G.Adj v a2 ∧ (∀ y ∈ r1, G.Adj v y → y = a1) ∧ (∀ y ∈ r2, G.Adj v y → y = a2) := by
  obtain ⟨-, -, -, hrs0, -⟩ := ban_facts hr0 ha0 hb0
  obtain ⟨-, -, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨-, -, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  have hPout' : ∀ x ∈ P, x ∉ A ∪ B ∪ C := fun x hx => (hPout x hx).1
  have h2 := claimA hG hnd hS hr0 ha0 hb0 hvB hP hPv hPb hPout hPint hvr0 hst ha1 hb1 ha2 hb2 h1
  have B1 : ∀ y ∈ r1, G.Adj v y → y = a1 := by
    intro y hy hvy
    by_contra hya
    have := link_b hG hS hrs0 hP hPv hPb hPout' hPint hvb0 hst ha1 hb1 ha2 hb2 ⟨y, hy, hya, hvy⟩ h2
    have n1 := hvB b1 hb1B
    have n2 := hvB b2 hb2B
    tauto
  have B2 : ∀ y ∈ r2, G.Adj v y → y = a2 := by
    intro y hy hvy
    by_contra hya
    have := link_b hG hS hrs0 hP hPv hPb hPout' hPint hvb0 (step_symm hst) ha2 hb2 ha1 hb1
      ⟨y, hy, hya, hvy⟩ h1
    have n1 := hvB b1 hb1B
    have n2 := hvB b2 hb2B
    tauto
  obtain ⟨y, hy, hvy⟩ := h1
  obtain ⟨z, hz, hvz⟩ := h2
  refine ⟨?_, ?_, B1, B2⟩
  · rw [← B1 y hy hvy]; exact hvy
  · rw [← B2 z hz hvz]; exact hvz
theorem main111 (hG : OddPrism.IsBerge G) (hK4 : ¬ OddPrism.AppearsIn OddPrism.K4 G)
    (hS : OddPrism.IsStepConnected G A C B)
    (r₀ : List V) (hr₀ : OddPrism.IsBanister G A C B r₀) (a₀ b₀ : V)
    (ha₀ : r₀.head? = some a₀) (hb₀ : r₀.getLast? = some b₀)
    (v : V) (hv : v ∉ A ∪ B ∪ C) (hvAC : ∃ x ∈ A ∪ C, G.Adj v x) (hvB : ∀ x ∈ B, ¬ G.Adj v x)
    (P : List V) (hP : OddPrism.IsInducedPath G P) (hPv : P.head? = some v)
    (hPb : P.getLast? = some b₀)
    (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C ∧ x ≠ a₀)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) :
    OddPrism.IsLeftStar G A C B v := by
  have hG' : Main.IsBerge G := hG
  have hnd := not_nd_of_not_appearsIn G hK4
  have hP' : Main.IsInducedPath G P := hP
  obtain ⟨hAB, hAC, hBC, -⟩ := hS.1
  obtain ⟨hip0, hout0, hl0, hrs0, hint0⟩ := ban_facts hr₀ ha₀ hb₀
  have hvb0 : v ≠ b₀ := by
    rintro rfl; obtain ⟨x, hx, hvx⟩ := hvAC; exact hrs0.2.2 x hx hvx
  have hvr0 : v ∉ r₀ := by
    intro hm
    obtain ⟨x, hx, hvx⟩ := hvAC
    by_cases h1 : v = a₀
    · exact (hPout v (List.mem_of_mem_head? hPv)).2 h1
    refine hint0 v hm h1 hvb0 x ?_ hvx
    rcases hx with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have c1 := fun {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2) (h1 : ∃ y ∈ r1, G.Adj v y) =>
    claim1 hG' hnd hS hr₀ ha₀ hb₀ hvB hP' hPv hPb hPout hPint hvr0 hvb0 hst ha1 hb1 ha2 hb2 h1
  have noC : ∀ c ∈ C, ¬ G.Adj v c := by
    intro c hc hvc
    obtain ⟨r1, r2, hst, hc'⟩ := hS.2.1 c (Or.inr hc)
    obtain ⟨a1, b1, ha1, hb1⟩ := rung_ends hst.1
    obtain ⟨a2, b2, ha2, hb2⟩ := rung_ends hst.2.1
    obtain ⟨-, ha1A, -, -⟩ := rung_cls hst.1 ha1 hb1
    obtain ⟨-, ha2A, -, -⟩ := rung_cls hst.2.1 ha2 hb2
    rcases hc' with hc' | hc'
    · have := (c1 hst ha1 hb1 ha2 hb2 ⟨c, hc', hvc⟩).2.2.1 c hc' hvc
      subst this; exact Set.disjoint_left.1 hAC ha1A hc
    · have := (c1 (step_symm hst) ha2 hb2 ha1 hb1 ⟨c, hc', hvc⟩).2.2.1 c hc' hvc
      subst this; exact Set.disjoint_left.1 hAC ha2A hc
  have compA : ∀ a ∈ A, G.Adj v a := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, haA, hva⟩ := hcon
    obtain ⟨a', ha'A, hva'⟩ : ∃ a' ∈ A, G.Adj v a' := by
      obtain ⟨x, hx, hvx⟩ := hvAC
      rcases hx with hx | hx
      · exact ⟨x, hx, hvx⟩
      · exact absurd hvx (noC x hx)
    classical
    obtain ⟨r1, r2, hst, ⟨x, hxX, hx1⟩, ⟨y, hyY, hy2⟩⟩ :=
      hS.2.2.1 {z | z ∈ A ∧ G.Adj v z} {z | z ∈ A ∧ ¬ G.Adj v z} ⟨a', ha'A, hva'⟩ ⟨a, haA, hva⟩
        (Set.disjoint_left.2 fun z h1 h2 => h2.2 h1.2)
        (by ext z; by_cases h : G.Adj v z <;> simp [h])
    obtain ⟨a1, b1, ha1, hb1⟩ := rung_ends hst.1
    obtain ⟨a2, b2, ha2, hb2⟩ := rung_ends hst.2.1
    rw [ha1] at hx1; cases hx1
    rw [ha2] at hy2; cases hy2
    exact hyY.2 (c1 hst ha1 hb1 ha2 hb2 ⟨x, List.mem_of_mem_head? ha1, hxX.2⟩).2.1
  exact ⟨hv, compA, fun x hx => hx.elim (hvB x) (noC x)⟩
end m111
end SPGT.S13CL
open StrongPerfectGraph.OddPrism in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (A C B : Set V) (hS : IsStepConnected G A C B)
    (r₀ : List V) (hr₀ : IsBanister G A C B r₀) (a₀ b₀ : V)
    (ha₀ : r₀.head? = some a₀) (hb₀ : r₀.getLast? = some b₀)
    (v : V) (hv : v ∉ A ∪ B ∪ C) (hvAC : ∃ x ∈ A ∪ C, G.Adj v x) (hvB : ∀ x ∈ B, ¬ G.Adj v x)
    (P : List V) (hP : IsInducedPath G P) (hPv : P.head? = some v) (hPb : P.getLast? = some b₀)
    (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C ∧ x ≠ a₀)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) :
    IsLeftStar G A C B v :=
  SPGT.S13CL.main111 hG hK4 hS r₀ hr₀ a₀ b₀ ha₀ hb₀ v hv hvAC hvB P hP hPv hPb hPout hPint
