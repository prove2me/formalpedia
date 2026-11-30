-- Prove2me | solution 1 for StrongPerfectGraph.OddPrism.one_breaker_balanced_skew_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:24:15.54532+00:00
-- url     : https://prove2.me/submissions/9cbd4c19-5aed-4204-b13a-ac53bd45b464

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Theorems.hex_a4.hex_fe.Thm_SPGT_Tools_lemma_2_4
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_a3.hex_73.Def_StrongPerfectGraph_OddPrism_IsThreeBreaker
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_48.hex_a8.Thm_SPGT_Tools_lemma_2_2
import Theorems.hex_43.hex_e3.Thm_SPGT_S13_lemma_11_1
import Theorems.hex_73.hex_f6.Thm_SPGT_S13_lemma_11_2
import Theorems.hex_a0.hex_59.Thm_StrongPerfectGraph_OddPrism_no_anticonnected_breaking_set
import Theorems.hex_06.hex_18.Thm_SPGT_Tools_lemma_2_6
import Theorems.hex_1a.hex_fb.Thm_SPGT_Tools_lemma_2_7_1
import Theorems.hex_9a.hex_d5.Thm_SPGT_Tools_lemma_4_5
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
set_option autoImplicit false
namespace SPGT.S13B
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem ip_ne {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) : l ≠ [] := h.1
theorem ip_nodup {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) : l.Nodup := h.2.1
theorem ip_adj_iff {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) : G.Adj l[i] l[j] ↔ (i + 1 = j ∨ j + 1 = i) :=
  h.2.2 ⟨i, hi⟩ ⟨j, hj⟩
theorem ip_reverse {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega
theorem ip_reverse_iff {G : SimpleGraph V} {P : List V} :
    IsInducedPath G P.reverse ↔ IsInducedPath G P :=
  ⟨fun h => by simpa using ip_reverse h, ip_reverse⟩
theorem ip_dropLast {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) (h2 : 2 ≤ l.length) :
    IsInducedPath G l.dropLast := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, hnd.sublist (List.dropLast_sublist l), ?_⟩
  · intro h0
    have := congrArg List.length h0
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_dropLast] at hi hj
    have := hadj ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa [List.getElem_dropLast] using this
theorem ip_take {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {k : ℕ} (hk : 0 < k) :
    IsInducedPath G (l.take k) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · intro h0
    rw [List.take_eq_nil_iff] at h0
    rcases h0 with h0 | h0
    · omega
    · exact hne h0
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    have := hadj ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa [List.getElem_take] using this
theorem ip_drop {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {k : ℕ}
    (hk : k < l.length) : IsInducedPath G (l.drop k) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h0
    have := congrArg List.length h0
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    have := hadj ⟨k + i, by omega⟩ ⟨k + j, by omega⟩
    simp only [List.get_eq_getElem, List.getElem_drop] at this ⊢
    rw [this]; omega
theorem ip_append_single {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) := by
  obtain ⟨hne, hnd, hA⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro x hx z hz
    simp at hz
    subst hz
    rintro rfl
    exact hw hx
  · have key : ∀ i : ℕ, ∀ hi : i < l.length, (G.Adj l[i] w ↔ i + 1 = l.length) := by
      intro i hi
      rw [hadj _ (List.getElem_mem hi), List.getLast?_eq_getElem?]
      constructor
      · intro h
        rw [List.getElem?_eq_getElem (by omega)] at h
        have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
        omega
      · intro h
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        congr 1
        omega
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append, List.length_singleton] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 l.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 l.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · have hj' : j.1 = l.length := by omega
      rw [List.getElem_append_left hil, List.getElem_append_right hjl]
      simp only [hj', Nat.sub_self, List.getElem_singleton]
      rw [key _ hil]
      omega
    · have hi' : i.1 = l.length := by omega
      rw [List.getElem_append_right hil, List.getElem_append_left hjl]
      simp only [hi', Nat.sub_self, List.getElem_singleton]
      rw [G.adj_comm, key _ hjl]
      omega
    · have hi' : i.1 = l.length := by omega
      have hj' : j.1 = l.length := by omega
      rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      simp [hi', hj']
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  obtain ⟨hne, hnd, hA⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨by simp, List.nodup_cons.mpr ⟨hw, hnd⟩, ?_⟩
  have key : ∀ i : ℕ, ∀ hi : i < l.length, (G.Adj w l[i] ↔ i = 0) := by
    intro i hi
    rw [hadj _ (List.getElem_mem hi), List.head?_eq_getElem?]
    constructor
    · intro h
      rw [List.getElem?_eq_getElem (by omega)] at h
      have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
      omega
    · intro h
      subst h
      rw [List.getElem?_eq_getElem (by omega)]
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_cons] at hi hj
  simp only [List.get_eq_getElem]
  rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
  · simp
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [key j (by simp at hj; omega)]
    omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, key i (by simp at hi; omega)]
    omega
  · simp only [List.getElem_cons_succ]
    have := hA ⟨i, by simp at hi; omega⟩ ⟨j, by simp at hj; omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem ip_pair {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : IsInducedPath G [x, y] := by
  refine ip_cons (ip_single G y) (by simp [h.ne]) ?_
  intro z hz
  simp at hz
  subst hz
  simp [h]
theorem mem_of_head {l : List V} {x : V} (h : l.head? = some x) : x ∈ l :=
  List.mem_of_mem_head? h
theorem mem_of_last {l : List V} {x : V} (h : l.getLast? = some x) : x ∈ l :=
  List.mem_of_getLast? h
theorem head_ne_last_of_len {l : List V} (hnd : l.Nodup) (h2 : 2 ≤ l.length)
    {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z) : x ≠ z := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
  rintro rfl
  have := (hnd.getElem_inj_iff).mp ((Option.some_inj.mp hx).trans (Option.some_inj.mp hz).symm)
  omega
theorem len_two_of_ne {l : List V} {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z)
    (hxz : x ≠ z) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at hx
  · simp at hx hz; exact absurd (hx.symm.trans hz) hxz
  · simp
theorem head_eq_getElem {l : List V} {x : V} (hx : l.head? = some x) (h : 0 < l.length) :
    l[0] = x := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h] at hx
  exact Option.some_inj.mp hx
theorem last_eq_getElem {l : List V} {x : V} (hx : l.getLast? = some x) (h : 0 < l.length) :
    l[l.length - 1] = x := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  exact Option.some_inj.mp hx
theorem exists_index {l : List V} {x : V} (hx : x ∈ l) : ∃ i, ∃ hi : i < l.length, l[i] = x := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, h⟩
theorem idx_inj {l : List V} (hnd : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : l[i] = l[j]) : i = j := (hnd.getElem_inj_iff).mp h
theorem ip_adj_mem {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {x y : V}
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hx : l[i] = x) (hy : l[j] = y) :
    G.Adj x y ↔ (i + 1 = j ∨ j + 1 = i) := by
  subst hx hy; exact ip_adj_iff h hi hj
theorem exists_max_idx (l : List V) (P : V → Prop) (h : ∃ i, ∃ hi : i < l.length, P l[i]) :
    ∃ i, ∃ hi : i < l.length, P l[i] ∧ ∀ t, ∀ ht : t < l.length, i < t → ¬ P l[t] := by
  classical
  let S := (Finset.range l.length).filter (fun t => ∃ ht : t < l.length, P l[t])
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hp⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hp⟩⟩
  obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  refine ⟨S.max' hS, hm2, hm3, fun t ht hlt hp => ?_⟩
  have : t ≤ S.max' hS := S.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hp⟩)
  omega
theorem exists_min_idx (l : List V) (P : V → Prop) (h : ∃ i, ∃ hi : i < l.length, P l[i]) :
    ∃ i, ∃ hi : i < l.length, P l[i] ∧ ∀ t, ∀ ht : t < l.length, t < i → ¬ P l[t] := by
  classical
  let S := (Finset.range l.length).filter (fun t => ∃ ht : t < l.length, P l[t])
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hp⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hp⟩⟩
  obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_filter.mp (S.min'_mem hS)
  refine ⟨S.min' hS, hm2, hm3, fun t ht hlt hp => ?_⟩
  have : S.min' hS ≤ t := S.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hp⟩)
  omega
theorem ip_cons_drop {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {v : V}
    (hv : v ∉ l) {j : ℕ} (hj : j < l.length) (hadj : G.Adj v l[j])
    (hnot : ∀ t, ∀ ht : t < l.length, j < t → ¬ G.Adj v l[t]) :
    IsInducedPath G (v :: l.drop j) := by
  refine ip_cons (ip_drop h hj) (fun hm => hv (List.drop_subset _ _ hm)) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := exists_index hx
  simp only [List.length_drop] at hi
  rw [List.getElem_drop, List.head?_drop, List.getElem?_eq_getElem hj]
  constructor
  · intro ha
    by_cases hi0 : i = 0
    · subst hi0; simp
    · exact absurd ha (hnot (j + i) (by omega) (by omega))
  · intro he
    have := idx_inj (ip_nodup h) (by omega) hj (Option.some_inj.mp he).symm
    have hi0 : i = 0 := by omega
    subst hi0; simpa using hadj
def RW (G : SimpleGraph V) (X : Set V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ X ∧ b ∈ X)
theorem RW.refl' (G : SimpleGraph V) (X : Set V) (u : V) : RW G X u u :=
  Relation.ReflTransGen.refl
theorem RW.single' {G : SimpleGraph V} {X : Set V} {u v : V} (h : G.Adj u v) (hu : u ∈ X)
    (hv : v ∈ X) : RW G X u v :=
  Relation.ReflTransGen.single ⟨h, hu, hv⟩
theorem RW.trans' {G : SimpleGraph V} {X : Set V} {u v w : V} (h1 : RW G X u v)
    (h2 : RW G X v w) : RW G X u w :=
  Relation.ReflTransGen.trans h1 h2
theorem RW.symm' {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) : RW G X v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩ ih
theorem RW.mono' {G : SimpleGraph V} {X Y : Set V} (hXY : X ⊆ Y) {u v : V} (h : RW G X u v) :
    RW G Y u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hbc.1, hXY hbc.2.1, hXY hbc.2.2⟩
theorem RW.closed' {G : SimpleGraph V} {X Y : Set V}
    (hY : ∀ a ∈ Y, ∀ b ∈ X, G.Adj a b → b ∈ Y) {u v : V} (h : RW G X u v) (hu : u ∈ Y) :
    v ∈ Y := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hY _ ih _ hbc.2.2 hbc.1
theorem RW.mem' {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) (hu : u ∈ X) :
    v ∈ X := by
  induction h with
  | refl => exact hu
  | tail _ hbc _ => exact hbc.2.2
theorem RW_of_walk {G : SimpleGraph V} {X : Set V} :
    ∀ {x y : X} (p : (G.induce X).Walk x y), RW G X x.1 y.1
  | _, _, .nil => Relation.ReflTransGen.refl
  | x, _, .cons (v := z) h p => Relation.ReflTransGen.head ⟨h, x.2, z.2⟩ (RW_of_walk p)
theorem reach_of_RW {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) (hu : u ∈ X)
    (hv : v ∈ X) : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ hbc ih =>
    have hb : b ∈ X := hbc.2.1
    refine (ih hb).trans ?_
    have : (G.induce X).Adj ⟨b, hb⟩ ⟨c, hv⟩ := hbc.1
    exact this.reachable
theorem conn_iff_RW {G : SimpleGraph V} {X : Set V} :
    StrongPerfectGraph.Main.IsConnectedSet G X ↔ ∀ u ∈ X, ∀ v ∈ X, RW G X u v := by
  constructor
  · intro h u hu v hv
    obtain ⟨p⟩ := h u hu v hv
    exact RW_of_walk p
  · intro h u hu v hv
    exact reach_of_RW (h u hu v hv) hu hv
theorem conn_of_root {G : SimpleGraph V} {X : Set V} (x₀ : V)
    (h : ∀ v ∈ X, RW G X x₀ v) : StrongPerfectGraph.Main.IsConnectedSet G X :=
  conn_iff_RW.mpr fun u hu v hv => (h u hu).symm'.trans' (h v hv)
def compOf (G : SimpleGraph V) (X : Set V) (v : V) : Set V := {w | w ∈ X ∧ RW G X v w}
theorem compOf_sub (G : SimpleGraph V) (X : Set V) (v : V) : compOf G X v ⊆ X :=
  fun _ h => h.1
theorem self_mem_compOf {G : SimpleGraph V} {X : Set V} {v : V} (hv : v ∈ X) :
    v ∈ compOf G X v := ⟨hv, Relation.ReflTransGen.refl⟩
theorem compOf_conn (G : SimpleGraph V) (X : Set V) (v : V) :
    StrongPerfectGraph.Main.IsConnectedSet G (compOf G X v) := by
  rw [conn_iff_RW]
  have key : ∀ w ∈ compOf G X v, RW G (compOf G X v) v w := by
    intro w hw
    obtain ⟨hwX, hr⟩ := hw
    have : ∀ y, RW G X v y → y ∈ X → RW G (compOf G X v) v y := by
      intro y hy
      induction hy with
      | refl => intro hv; exact Relation.ReflTransGen.refl
      | @tail b c hvb hbc ih =>
        intro _
        have hbX : b ∈ X := hbc.2.1
        refine Relation.ReflTransGen.tail (ih hbX) ⟨hbc.1, ⟨hbX, hvb⟩, ⟨hbc.2.2, ?_⟩⟩
        exact Relation.ReflTransGen.tail hvb hbc
    exact this w hr hwX
  intro u hu w hw
  exact (key u hu).symm'.trans' (key w hw)
theorem compOf_adj {G : SimpleGraph V} {X : Set V} {v a b : V} (ha : a ∈ compOf G X v)
    (hb : b ∈ X) (hab : G.Adj a b) : b ∈ compOf G X v :=
  ⟨hb, Relation.ReflTransGen.tail ha.2 ⟨hab, ha.1, hb⟩⟩
theorem compOf_RW {G : SimpleGraph V} {X : Set V} {v a b : V} (ha : a ∈ compOf G X v)
    (h : RW G X a b) : b ∈ compOf G X v :=
  ⟨h.mem' ha.1, ha.2.trans' h⟩
theorem compOf_symm {G : SimpleGraph V} {X : Set V} {v w : V} (hw : w ∈ compOf G X v)
    (hv : v ∈ X) : v ∈ compOf G X w := ⟨hv, hw.2.symm'⟩
theorem compOf_isComponent {G : SimpleGraph V} {X : Set V} {v : V} (hv : v ∈ X) :
    StrongPerfectGraph.Main.IsComponentOf G X (compOf G X v) := by
  refine ⟨⟨v, self_mem_compOf hv⟩, compOf_sub G X v, compOf_conn G X v, ?_⟩
  intro D hCD hDX hD d hd
  have := (conn_iff_RW.mp hD) v (hCD (self_mem_compOf hv)) d hd
  exact ⟨hDX hd, this.mono' hDX⟩
theorem comp_eq_of_conn {G : SimpleGraph V} {X C : Set V}
    (hX : StrongPerfectGraph.Main.IsConnectedSet G X)
    (hC : StrongPerfectGraph.Main.IsComponentOf G X C) : X ⊆ C :=
  hC.2.2.2 X hC.2.1 le_rfl hX
theorem conn_insert {G : SimpleGraph V} {F : Set V} {a f : V}
    (hF : StrongPerfectGraph.Main.IsConnectedSet G F) (hf : f ∈ F) (haf : G.Adj a f) :
    StrongPerfectGraph.Main.IsConnectedSet G (insert a F) := by
  apply conn_of_root f
  intro v hv
  rcases hv with rfl | hv
  · exact RW.single' haf.symm (Or.inr hf) (Or.inl rfl)
  · exact ((conn_iff_RW.mp hF) f hf v hv).mono' (Set.subset_insert _ _)
theorem ip_main {G : SimpleGraph V} {p : List V} (h : StrongPerfectGraph.Main.IsInducedPath G p) :
    IsInducedPath G p := h
theorem ip_to_main {G : SimpleGraph V} {p : List V} (h : IsInducedPath G p) :
    StrongPerfectGraph.Main.IsInducedPath G p := h
section strip
variable {G : SimpleGraph V} {A C B : Set V}
theorem sc_strip (h : IsStepConnected G A C B) : StrongPerfectGraph.DoubleSplit.IsStrip G A C B :=
  h.1
theorem sc_AB (h : IsStepConnected G A C B) : Disjoint A B := h.1.1
theorem sc_AC (h : IsStepConnected G A C B) : Disjoint A C := h.1.2.1
theorem sc_BC (h : IsStepConnected G A C B) : Disjoint B C := h.1.2.2.1
theorem sc_Ane (h : IsStepConnected G A C B) : A.Nonempty := h.1.2.2.2.1
theorem sc_Bne (h : IsStepConnected G A C B) : B.Nonempty := h.1.2.2.2.2.1
theorem disj_mem {X Y : Set V} (h : Disjoint X Y) {x : V} (hx : x ∈ X) (hy : x ∈ Y) : False :=
  Set.disjoint_left.mp h hx hy
theorem dsrung_reverse {p : List V} (h : StrongPerfectGraph.DoubleSplit.IsRung G A C B p) :
    StrongPerfectGraph.DoubleSplit.IsRung G B C A p.reverse := by
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨ip_to_main (ip_reverse (ip_main hp)), b, a, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_reverse]; exact hb
  · rw [List.getLast?_reverse]; exact ha
  · intro v hv; exact hB v (List.mem_reverse.mp hv)
  · intro v hv; exact hA v (List.mem_reverse.mp hv)
  · intro v hv h1 h2; exact hC v (List.mem_reverse.mp hv) h2 h1
theorem strip_reverse (h : StrongPerfectGraph.DoubleSplit.IsStrip G A C B) :
    StrongPerfectGraph.DoubleSplit.IsStrip G B C A := by
  obtain ⟨hAB, hAC, hBC, hA, hB, hr⟩ := h
  refine ⟨hAB.symm, hBC, hAC, hB, hA, ?_⟩
  intro v hv
  have hv' : v ∈ A ∪ B ∪ C := by
    rcases hv with (h | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  obtain ⟨p, hp, hvp⟩ := hr v hv'
  exact ⟨p.reverse, dsrung_reverse hp, List.mem_reverse.mpr hvp⟩
theorem rung_reverse {p : List V} (h : IsRung G A C B p) : IsRung G B C A p.reverse := by
  obtain ⟨hp, a, b, ha, hb, haA, hbB, hC⟩ := h
  refine ⟨ip_reverse hp, b, a, ?_, ?_, hbB, haA, ?_⟩
  · rw [List.head?_reverse]; exact hb
  · rw [List.getLast?_reverse]; exact ha
  · intro v hv h1 h2; exact hC v (List.mem_reverse.mp hv) h2 h1
theorem step_reverse {r₁ r₂ : List V} (h : IsStep G A C B r₁ r₂) :
    IsStep G B C A r₁.reverse r₂.reverse := by
  obtain ⟨h1, h2, hd, hadj⟩ := h
  refine ⟨rung_reverse h1, rung_reverse h2, ?_, ?_⟩
  · intro x hx hx2; exact hd x (List.mem_reverse.mp hx) (List.mem_reverse.mp hx2)
  · intro x hx y hy
    rw [hadj x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)]
    simp only [List.head?_reverse, List.getLast?_reverse]
    tauto
theorem sc_reverse (h : IsStepConnected G A C B) : IsStepConnected G B C A := by
  obtain ⟨hs, hstep, hpA, hpB⟩ := h
  refine ⟨strip_reverse hs, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ A ∪ B ∪ C := by
      rcases hv with (h | h) | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    obtain ⟨r₁, r₂, hst, hm⟩ := hstep v hv'
    refine ⟨r₁.reverse, r₂.reverse, step_reverse hst, ?_⟩
    simpa [List.mem_reverse] using hm
  · intro X Y hX hY hXY hU
    obtain ⟨r₁, r₂, hst, ⟨x, hx, hx1⟩, ⟨y, hy, hy2⟩⟩ := hpB X Y hX hY hXY hU
    refine ⟨r₁.reverse, r₂.reverse, step_reverse hst, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
    · rw [List.head?_reverse]; exact hx1
    · rw [List.head?_reverse]; exact hy2
  · intro X Y hX hY hXY hU
    obtain ⟨r₁, r₂, hst, ⟨x, hx, hx1⟩, ⟨y, hy, hy2⟩⟩ := hpA X Y hX hY hXY hU
    refine ⟨r₁.reverse, r₂.reverse, step_reverse hst, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
    · rw [List.getLast?_reverse]; exact hx1
    · rw [List.getLast?_reverse]; exact hy2
theorem dsrung_A_head {p : List V} (h : StrongPerfectGraph.DoubleSplit.IsRung G A C B p) {a : V}
    (hap : a ∈ p) (haA : a ∈ A) : p.head? = some a := by
  obtain ⟨_, a', b, ha, _, hA, _, _⟩ := h
  rw [ha, (hA a hap).mp haA]
theorem A_nbr (h : StrongPerfectGraph.DoubleSplit.IsStrip G A C B) :
    ∀ a ∈ A, ∃ x ∈ B ∪ C, G.Adj a x := by
  intro a haA
  obtain ⟨hAB, hAC, hBC, _, _, hr⟩ := h
  obtain ⟨p, hp, hap⟩ := hr a (Or.inl (Or.inl haA))
  have hhead := dsrung_A_head hp hap haA
  obtain ⟨hip, a', b, ha', hb, hA, hB, hC⟩ := hp
  have haa' : a = a' := Option.some_inj.mp (hhead.symm.trans ha')
  subst haa'
  have hbp : b ∈ p := mem_of_last hb
  have hbB : b ∈ B := (hB b hbp).mpr rfl
  have hab : a ≠ b := fun e => disj_mem hAB haA (e ▸ hbB)
  have h2 := len_two_of_ne hhead hb hab
  have hp0 : p[0] = a := head_eq_getElem hhead (by omega)
  have hadj : G.Adj p[0] p[1] := (ip_adj_iff (ip_main hip) (by omega) (by omega)).mpr (Or.inl rfl)
  rw [hp0] at hadj
  refine ⟨p[1], ?_, hadj⟩
  have hne : p[1] ≠ a := fun e => hadj.ne e.symm
  by_cases h1b : p[1] = b
  · exact Or.inl (h1b ▸ hbB)
  · exact Or.inr (hC _ (List.getElem_mem _) hne h1b)
theorem B_nbr (h : StrongPerfectGraph.DoubleSplit.IsStrip G A C B) :
    ∀ b ∈ B, ∃ x ∈ A ∪ C, G.Adj b x :=
  A_nbr (strip_reverse h)
theorem rung_A_head (hAB : Disjoint A B) (hAC : Disjoint A C) {p : List V} (h : IsRung G A C B p)
    {a : V} (hap : a ∈ p) (haA : a ∈ A) : p.head? = some a := by
  obtain ⟨_, a', b, ha', hb, _, hbB, hC⟩ := h
  by_cases e : a = a'
  · rw [ha', e]
  · by_cases e2 : a = b
    · exact absurd (e2 ▸ hbB) (fun hb' => disj_mem hAB haA hb')
    · exact absurd (hC a hap e e2) (fun hc => disj_mem hAC haA hc)
theorem rung_B_last (hAB : Disjoint A B) (hBC : Disjoint B C) {p : List V} (h : IsRung G A C B p)
    {b : V} (hbp : b ∈ p) (hbB : b ∈ B) : p.getLast? = some b := by
  have := rung_A_head hAB.symm hBC (rung_reverse h) (List.mem_reverse.mpr hbp) hbB
  rwa [List.head?_reverse] at this
theorem A_nonnbr (h : IsStepConnected G A C B) : ∀ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b := by
  intro a haA
  have hAB := sc_AB h; have hAC := sc_AC h
  obtain ⟨r₁, r₂, hst, hm⟩ := h.2.1 a (Or.inl (Or.inl haA))
  obtain ⟨h1, h2, _, hadj⟩ := hst
  rcases hm with hm | hm
  · have hh := rung_A_head hAB hAC h1 hm haA
    obtain ⟨_, a₂, b₂, ha₂, hb₂, ha₂A, hb₂B, _⟩ := h2
    refine ⟨b₂, hb₂B, fun hab => ?_⟩
    have := (hadj a hm b₂ (mem_of_last hb₂)).mp hab
    rcases this with ⟨_, e⟩ | ⟨e, _⟩
    · have : b₂ = a₂ := Option.some_inj.mp (e.symm.trans ha₂)
      exact disj_mem hAB ha₂A (this ▸ hb₂B)
    · obtain ⟨_, a₁, b₁, ha₁, hb₁, _, hb₁B, _⟩ := h1
      have e1 : a = b₁ := Option.some_inj.mp (e.symm.trans hb₁)
      exact disj_mem hAB haA (e1 ▸ hb₁B)
  · have hh := rung_A_head hAB hAC h2 hm haA
    obtain ⟨_, a₁, b₁, ha₁, hb₁, ha₁A, hb₁B, _⟩ := h1
    refine ⟨b₁, hb₁B, fun hab => ?_⟩
    have := (hadj b₁ (mem_of_last hb₁) a hm).mp hab.symm
    rcases this with ⟨e, _⟩ | ⟨_, e⟩
    · have : b₁ = a₁ := Option.some_inj.mp (e.symm.trans ha₁)
      exact disj_mem hAB ha₁A (this ▸ hb₁B)
    · obtain ⟨_, a₂, b₂, ha₂, hb₂, _, hb₂B, _⟩ := h2
      have e1 : a = b₂ := Option.some_inj.mp (e.symm.trans hb₂)
      exact disj_mem hAB haA (e1 ▸ hb₂B)
theorem B_nonnbr (h : IsStepConnected G A C B) : ∀ b ∈ B, ∃ a ∈ A, ¬ G.Adj b a :=
  A_nonnbr (sc_reverse h)
theorem A_two (h : IsStepConnected G A C B) (a : V) (ha : a ∈ A) : ∃ a' ∈ A, a' ≠ a := by
  have hAB := sc_AB h; have hAC := sc_AC h
  obtain ⟨r₁, r₂, hst, _⟩ := h.2.1 a (Or.inl (Or.inl ha))
  obtain ⟨h1, h2, hd, _⟩ := hst
  obtain ⟨_, a₁, _, ha₁, _, ha₁A, _, _⟩ := h1
  obtain ⟨_, a₂, _, ha₂, _, ha₂A, _, _⟩ := h2
  have hne : a₁ ≠ a₂ := fun e => hd a₁ (mem_of_head ha₁) (e ▸ mem_of_head ha₂)
  by_cases e : a₁ = a
  · exact ⟨a₂, ha₂A, fun e2 => hne (e.trans e2.symm)⟩
  · exact ⟨a₁, ha₁A, e⟩
theorem B_conn (h : IsStepConnected G A C B) :
    StrongPerfectGraph.Main.IsConnectedSet G B := by
  obtain ⟨b₀, hb₀⟩ := sc_Bne h
  have hAB := sc_AB h; have hBC := sc_BC h
  by_contra hc
  set X := {b | b ∈ B ∧ RW G B b₀ b} with hXdef
  have hY : ({b | b ∈ B ∧ ¬ RW G B b₀ b} : Set V).Nonempty := by
    by_contra hY
    apply hc
    apply conn_of_root b₀
    intro v hv
    by_contra hr
    exact hY ⟨v, hv, hr⟩
  obtain ⟨r₁, r₂, hst, ⟨x, hx, hx1⟩, ⟨y, hy, hy2⟩⟩ := h.2.2.2 X {b | b ∈ B ∧ ¬ RW G B b₀ b}
    ⟨b₀, hb₀, RW.refl' G B b₀⟩ hY
    (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
    (by
      ext v; constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro hv
        by_cases hr : RW G B b₀ v
        · exact Or.inl ⟨hv, hr⟩
        · exact Or.inr ⟨hv, hr⟩)
  have hxy : G.Adj x y := (hst.2.2.2 x (mem_of_last hx1) y (mem_of_last hy2)).mpr (Or.inr ⟨hx1, hy2⟩)
  exact hy.2 (hx.2.trans' (RW.single' hxy hx.1 hy.1))
theorem dsrung_tail_RW (h : StrongPerfectGraph.DoubleSplit.IsStrip G A C B) {p : List V}
    (hp : StrongPerfectGraph.DoubleSplit.IsRung G A C B p) {b : V} (hb : p.getLast? = some b) :
    ∀ k, ∀ hk : k < p.length, 1 ≤ k → RW G (B ∪ C) p[k] b := by
  obtain ⟨hAB, hAC, hBC, _, _, _⟩ := h
  obtain ⟨hip, a, b', ha, hb', hA, hB, hC⟩ := hp
  have hbb : b' = b := Option.some_inj.mp (hb'.symm.trans hb)
  subst hbb
  have hpos : 0 < p.length := List.length_pos_iff.mpr hip.1
  have hlast := last_eq_getElem hb' hpos
  have h0 := head_eq_getElem ha hpos
  have hnd := ip_nodup (ip_main hip)
  have mem : ∀ k, ∀ hk : k < p.length, 1 ≤ k → p[k] ∈ B ∪ C := by
    intro k hk h1
    have hne : p[k] ≠ a := by
      intro e; rw [← h0] at e; have := idx_inj hnd hk (by omega) e; omega
    by_cases e : p[k] = b'
    · exact Or.inl ((hB _ (List.getElem_mem _)).mpr e)
    · exact Or.inr (hC _ (List.getElem_mem _) hne e)
  intro k
  induction' hd : p.length - 1 - k with d ih generalizing k
  · intro hk _
    have : k = p.length - 1 := by omega
    subst this; rw [hlast]; exact RW.refl' G _ _
  · intro hk h1
    have hk1 : k + 1 < p.length := by omega
    have hadj : G.Adj p[k] p[k+1] :=
      (ip_adj_iff (ip_main hip) hk hk1).mpr (Or.inl rfl)
    exact (RW.single' hadj (mem k hk h1) (mem (k+1) hk1 (by omega))).trans'
      (ih (k+1) (by omega) hk1 (by omega))
theorem BC_conn (h : IsStepConnected G A C B) :
    StrongPerfectGraph.Main.IsConnectedSet G (B ∪ C) := by
  obtain ⟨b₀, hb₀⟩ := sc_Bne h
  have hB := conn_iff_RW.mp (B_conn h)
  have hs := sc_strip h
  apply conn_of_root b₀
  intro v hv
  rcases hv with hv | hv
  · exact (hB b₀ hb₀ v hv).mono' Set.subset_union_left
  · obtain ⟨p, hp, hvp⟩ := hs.2.2.2.2.2 v (Or.inr hv)
    obtain ⟨hip, a, b, ha, hb, hA, hBi, hC⟩ := hp
    have hbB : b ∈ B := (hBi b (mem_of_last hb)).mpr rfl
    obtain ⟨k, hk, rfl⟩ := exists_index hvp
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      have hpos : 0 < p.length := by omega
      have := head_eq_getElem ha hpos
      exact disj_mem (sc_AC h) ((hA _ (List.getElem_mem _)).mpr this) hv
    have := dsrung_tail_RW hs ⟨hip, a, b, ha, hb, hA, hBi, hC⟩ hb k hk hk1
    exact ((hB b₀ hb₀ b hbB).mono' Set.subset_union_left).trans' this.symm'
theorem S_conn (h : IsStepConnected G A C B) :
    StrongPerfectGraph.Main.IsConnectedSet G (A ∪ B ∪ C) := by
  obtain ⟨b₀, hb₀⟩ := sc_Bne h
  have hBC := conn_iff_RW.mp (BC_conn h)
  have sub : B ∪ C ⊆ A ∪ B ∪ C := by
    intro x hx; rcases hx with hx | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  apply conn_of_root b₀
  intro v hv
  rcases hv with (hv | hv) | hv
  · obtain ⟨x, hx, hax⟩ := A_nbr (sc_strip h) v hv
    exact ((hBC b₀ (Or.inl hb₀) x hx).mono' sub).trans'
      (RW.single' hax.symm (sub hx) (Or.inl (Or.inl hv)))
  · exact (hBC b₀ (Or.inl hb₀) v (Or.inl hv)).mono' sub
  · exact (hBC b₀ (Or.inl hb₀) v (Or.inr hv)).mono' sub
end strip
section stair
variable {G : SimpleGraph V} {A C B : Set V}
theorem uBA (A C B : Set V) : B ∪ A ∪ C = A ∪ B ∪ C := by rw [Set.union_comm B A]
theorem leftStar_rev {v : V} : IsLeftStar G B C A v ↔ IsRightStar G A C B v := by
  unfold IsLeftStar IsRightStar
  rw [uBA]
theorem rightStar_rev {v : V} : IsRightStar G B C A v ↔ IsLeftStar G A C B v := by
  unfold IsLeftStar IsRightStar
  rw [uBA]
theorem major_rev {r : List V} {v : V} : IsMajor G B C A r.reverse v ↔ IsMajor G A C B r v := by
  unfold IsMajor
  rw [uBA]
  simp only [List.mem_reverse]
  tauto
theorem banister_reverse {r : List V} (h : IsBanister G A C B r) :
    IsBanister G B C A r.reverse := by
  obtain ⟨hp, hS, a, b, ha, hb, hla, hrb, hint⟩ := h
  refine ⟨ip_reverse hp, ?_, b, a, ?_, ?_, leftStar_rev.mpr hrb, rightStar_rev.mpr hla, ?_⟩
  · intro x hx; rw [uBA]; exact hS x (List.mem_reverse.mp hx)
  · rw [List.head?_reverse]; exact hb
  · rw [List.getLast?_reverse]; exact ha
  · intro x hx h1 h2 s hs; rw [uBA] at hs; exact hint x (List.mem_reverse.mp hx) h2 h1 s hs
theorem staircase_reverse {r : List V} (h : IsStaircase G A C B r) :
    IsStaircase G B C A r.reverse :=
  ⟨sc_reverse h.1, banister_reverse h.2.1, by simpa using h.2.2⟩
theorem maximal_reverse {r : List V} (h : IsMaximalStaircase G A C B r) :
    IsMaximalStaircase G B C A r.reverse := by
  refine ⟨staircase_reverse h.1, ?_⟩
  rintro ⟨A', C', B', r', hs, hBA, hAB, hCC, hss⟩
  apply h.2
  refine ⟨B', C', A', r'.reverse, staircase_reverse hs, hAB, hBA, hCC, ?_⟩
  rw [uBA] at hss
  rw [uBA A' C' B']
  exact hss
theorem strongly_reverse {r : List V} (h : IsStronglyMaximalStaircase G A C B r) :
    IsStronglyMaximalStaircase G B C A r.reverse := by
  refine ⟨maximal_reverse h.1, ?_⟩
  rcases h.2 with h2 | h2
  · exact Or.inl h2
  · right
    rintro ⟨A', C', B', r', hs, hss⟩
    exact h2 ⟨A', C', B', r', hs, by rw [uBA] at hss; exact hss⟩
theorem banister_data {r : List V} (h : IsBanister G A C B r) :
    ∃ a₀ b₀, r.head? = some a₀ ∧ r.getLast? = some b₀ ∧ IsLeftStar G A C B a₀ ∧
      IsRightStar G A C B b₀ ∧ (∀ x ∈ r, x ∉ A ∪ B ∪ C) ∧
      (∀ x ∈ r, x ≠ a₀ → x ≠ b₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) := by
  obtain ⟨_, hS, a, b, ha, hb, hla, hrb, hint⟩ := h
  exact ⟨a, b, ha, hb, hla, hrb, hS, hint⟩
theorem leftStar_not_rightStar (hA : A.Nonempty) {v : V} (h1 : IsLeftStar G A C B v)
    (h2 : IsRightStar G A C B v) : False := by
  obtain ⟨a, ha⟩ := hA
  exact h2.2.2 a (Or.inl ha) (h1.2.1 a ha)
end stair
theorem path_RW {G : SimpleGraph V} {X : Set V} {l : List V} (h : IsInducedPath G l) (lo : ℕ) :
    ∀ i (hi : i < l.length) (hlo : lo ≤ i),
      (∀ j (hj : j < l.length), lo ≤ j → j ≤ i → l[j] ∈ X) → RW G X l[lo] l[i] := by
  intro i
  induction i with
  | zero =>
    intro hi hlo _
    have : lo = 0 := by omega
    subst this; exact RW.refl' G X _
  | succ i ih =>
    intro hi hlo hX
    by_cases h0 : lo = i + 1
    · subst h0; exact RW.refl' G X _
    have hadj : G.Adj l[i] l[i+1] := (ip_adj_iff h (by omega) hi).mpr (Or.inl rfl)
    exact (ih (by omega) (by omega) fun j hj h1 h2 => hX j hj h1 (by omega)).trans'
      (RW.single' hadj (hX i (by omega) (by omega) (by omega)) (hX (i+1) hi (by omega) le_rfl))
end SPGT.S13B
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
section lib3
variable {V : Type*} {G : SimpleGraph V}
theorem ip_snoc {l : List V} {w : V} (h : Main.IsInducedPath G l) (hw : w ∉ l)
    (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) : Main.IsInducedPath G (l ++ [w]) := by
  have := ip_rev (ip_cons (ip_rev h) (by simpa using hw) (fun x hx => by
    rw [List.head?_reverse, G.adj_comm]; exact hadj x (List.mem_reverse.1 hx)))
  simpa using this
theorem ip_single (w : V) : Main.IsInducedPath G [w] := by
  refine ip_of (by simp) (by simp) ?_
  intro a b y z ha hb
  rcases a with _ | a <;> rcases b with _ | b <;> simp at ha hb
  subst ha; subst hb; simp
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
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
section rw
variable {V : Type*}
def RW (G : SimpleGraph V) (X : Set V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ X ∧ b ∈ X)
theorem RW.refl' (G : SimpleGraph V) (X : Set V) (u : V) : RW G X u u :=
  Relation.ReflTransGen.refl
theorem RW.single' {G : SimpleGraph V} {X : Set V} {u v : V} (h : G.Adj u v) (hu : u ∈ X)
    (hv : v ∈ X) : RW G X u v :=
  Relation.ReflTransGen.single ⟨h, hu, hv⟩
theorem RW.trans' {G : SimpleGraph V} {X : Set V} {u v w : V} (h1 : RW G X u v)
    (h2 : RW G X v w) : RW G X u w :=
  Relation.ReflTransGen.trans h1 h2
theorem RW.symm' {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) : RW G X v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩ ih
theorem RW.mono' {G : SimpleGraph V} {X Y : Set V} (hXY : X ⊆ Y) {u v : V} (h : RW G X u v) :
    RW G Y u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hbc.1, hXY hbc.2.1, hXY hbc.2.2⟩
theorem RW.closed' {G : SimpleGraph V} {X Y : Set V}
    (hY : ∀ a ∈ Y, ∀ b ∈ X, G.Adj a b → b ∈ Y) {u v : V} (h : RW G X u v) (hu : u ∈ Y) :
    v ∈ Y := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hY _ ih _ hbc.2.2 hbc.1
theorem RW.mem' {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) (hu : u ∈ X) :
    v ∈ X := by
  induction h with
  | refl => exact hu
  | tail _ hbc _ => exact hbc.2.2
theorem RW_of_walk {G : SimpleGraph V} {X : Set V} :
    ∀ {x y : X} (p : (G.induce X).Walk x y), RW G X x.1 y.1
  | _, _, .nil => Relation.ReflTransGen.refl
  | x, _, .cons (v := z) h p => Relation.ReflTransGen.head ⟨h, x.2, z.2⟩ (RW_of_walk p)
theorem reach_of_RW {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) (hu : u ∈ X)
    (hv : v ∈ X) : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ hbc ih =>
    have hb : b ∈ X := hbc.2.1
    refine (ih hb).trans ?_
    have : (G.induce X).Adj ⟨b, hb⟩ ⟨c, hv⟩ := hbc.1
    exact this.reachable
theorem conn_iff_RW {G : SimpleGraph V} {X : Set V} :
    StrongPerfectGraph.Main.IsConnectedSet G X ↔ ∀ u ∈ X, ∀ v ∈ X, RW G X u v := by
  constructor
  · intro h u hu v hv
    obtain ⟨p⟩ := h u hu v hv
    exact RW_of_walk p
  · intro h u hu v hv
    exact reach_of_RW (h u hu v hv) hu hv
theorem conn_of_root {G : SimpleGraph V} {X : Set V} (x₀ : V)
    (h : ∀ v ∈ X, RW G X x₀ v) : StrongPerfectGraph.Main.IsConnectedSet G X :=
  conn_iff_RW.mpr fun u hu v hv => (h u hu).symm'.trans' (h v hv)
def compOf (G : SimpleGraph V) (X : Set V) (v : V) : Set V := {w | w ∈ X ∧ RW G X v w}
theorem compOf_sub (G : SimpleGraph V) (X : Set V) (v : V) : compOf G X v ⊆ X :=
  fun _ h => h.1
theorem self_mem_compOf {G : SimpleGraph V} {X : Set V} {v : V} (hv : v ∈ X) :
    v ∈ compOf G X v := ⟨hv, Relation.ReflTransGen.refl⟩
theorem compOf_conn (G : SimpleGraph V) (X : Set V) (v : V) :
    StrongPerfectGraph.Main.IsConnectedSet G (compOf G X v) := by
  rw [conn_iff_RW]
  have key : ∀ w ∈ compOf G X v, RW G (compOf G X v) v w := by
    intro w hw
    obtain ⟨hwX, hr⟩ := hw
    have : ∀ y, RW G X v y → y ∈ X → RW G (compOf G X v) v y := by
      intro y hy
      induction hy with
      | refl => intro hv; exact Relation.ReflTransGen.refl
      | @tail b c hvb hbc ih =>
        intro _
        have hbX : b ∈ X := hbc.2.1
        refine Relation.ReflTransGen.tail (ih hbX) ⟨hbc.1, ⟨hbX, hvb⟩, ⟨hbc.2.2, ?_⟩⟩
        exact Relation.ReflTransGen.tail hvb hbc
    exact this w hr hwX
  intro u hu w hw
  exact (key u hu).symm'.trans' (key w hw)
theorem compOf_adj {G : SimpleGraph V} {X : Set V} {v a b : V} (ha : a ∈ compOf G X v)
    (hb : b ∈ X) (hab : G.Adj a b) : b ∈ compOf G X v :=
  ⟨hb, Relation.ReflTransGen.tail ha.2 ⟨hab, ha.1, hb⟩⟩
theorem compOf_RW {G : SimpleGraph V} {X : Set V} {v a b : V} (ha : a ∈ compOf G X v)
    (h : RW G X a b) : b ∈ compOf G X v :=
  ⟨h.mem' ha.1, ha.2.trans' h⟩
theorem compOf_symm {G : SimpleGraph V} {X : Set V} {v w : V} (hw : w ∈ compOf G X v)
    (hv : v ∈ X) : v ∈ compOf G X w := ⟨hv, hw.2.symm'⟩
theorem compOf_isComponent {G : SimpleGraph V} {X : Set V} {v : V} (hv : v ∈ X) :
    StrongPerfectGraph.Main.IsComponentOf G X (compOf G X v) := by
  refine ⟨⟨v, self_mem_compOf hv⟩, compOf_sub G X v, compOf_conn G X v, ?_⟩
  intro D hCD hDX hD d hd
  have := (conn_iff_RW.mp hD) v (hCD (self_mem_compOf hv)) d hd
  exact ⟨hDX hd, this.mono' hDX⟩
theorem comp_eq_of_conn {G : SimpleGraph V} {X C : Set V}
    (hX : StrongPerfectGraph.Main.IsConnectedSet G X)
    (hC : StrongPerfectGraph.Main.IsComponentOf G X C) : X ⊆ C :=
  hC.2.2.2 X hC.2.1 le_rfl hX
theorem conn_insert {G : SimpleGraph V} {F : Set V} {a f : V}
    (hF : StrongPerfectGraph.Main.IsConnectedSet G F) (hf : f ∈ F) (haf : G.Adj a f) :
    StrongPerfectGraph.Main.IsConnectedSet G (insert a F) := by
  apply conn_of_root f
  intro v hv
  rcases hv with rfl | hv
  · exact RW.single' haf.symm (Or.inr hf) (Or.inl rfl)
  · exact ((conn_iff_RW.mp hF) f hf v hv).mono' (Set.subset_insert _ _)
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
    ∃ p : List V, Main.IsInducedPath H p ∧ p.head? = some u ∧ p.getLast? = some v ∧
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
end rw
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
section h114
variable {V : Type*} {G : SimpleGraph V}
theorem berge_compl (h : Main.IsBerge G) : Main.IsBerge Gᶜ := ⟨h.2, by simpa using h.1⟩
theorem ip_append {L1 L2 : List V} (h1 : Main.IsInducedPath G L1) (h2 : Main.IsInducedPath G L2)
    (hd : ∀ x ∈ L1, x ∉ L2)
    (hc : ∀ x ∈ L1, ∀ y ∈ L2, G.Adj x y ↔ L1.getLast? = some x ∧ L2.head? = some y) :
    Main.IsInducedPath G (L1 ++ L2) := by
  have hn1 := h1.2.1
  have hn2 := h2.2.1
  refine ip_of (by simp [h1.1]) (List.nodup_append.2 ⟨hn1, hn2, fun x hx y hy hxy => hd x hx
    (hxy ▸ hy)⟩) ?_
  intro a b y z ha hb
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  simp only [List.length_append] at hal hbl
  rcases Nat.lt_or_ge a L1.length with ha1 | ha1 <;> rcases Nat.lt_or_ge b L1.length with hb1 | hb1
  · rw [List.getElem?_append_left ha1] at ha
    rw [List.getElem?_append_left hb1] at hb
    exact ip_adj h1 ha hb
  · rw [List.getElem?_append_left ha1] at ha
    rw [List.getElem?_append_right hb1] at hb
    rw [hc y (mem_of_get ha) z (mem_of_get hb), List.getLast?_eq_getElem?,
      List.head?_eq_getElem?]
    constructor
    · rintro ⟨e1, e2⟩
      have := nd_idx hn1 ha e1
      have := nd_idx hn2 hb e2
      omega
    · intro h
      rcases h with h | h
      · have e1 : a = L1.length - 1 := by omega
        have e2 : b - L1.length = 0 := by omega
        subst e1; rw [e2] at hb; exact ⟨ha, hb⟩
      · omega
  · rw [List.getElem?_append_right ha1] at ha
    rw [List.getElem?_append_left hb1] at hb
    rw [G.adj_comm, hc z (mem_of_get hb) y (mem_of_get ha), List.getLast?_eq_getElem?,
      List.head?_eq_getElem?]
    constructor
    · rintro ⟨e1, e2⟩
      have := nd_idx hn1 hb e1
      have := nd_idx hn2 ha e2
      omega
    · intro h
      rcases h with h | h
      · omega
      · have e1 : b = L1.length - 1 := by omega
        have e2 : a - L1.length = 0 := by omega
        subst e1; rw [e2] at ha; exact ⟨hb, ha⟩
  · rw [List.getElem?_append_right ha1] at ha
    rw [List.getElem?_append_right hb1] at hb
    rw [ip_adj h2 ha hb]
    omega
theorem mod_iff {i j n : ℕ} (hi : i < n + 1) (hj : j < n + 1) :
    (i + 1) % (n + 1) = j ↔ (i + 1 = j ∨ (i = n ∧ j = 0)) := by
  by_cases h : i + 1 < n + 1
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = n + 1 := by omega
    rw [this, Nat.mod_self]; omega
theorem head_idx {M : List V} (hnd : M.Nodup) {j : ℕ} (hj : j < M.length) :
    M.head? = some M[j] ↔ j = 0 := by
  rw [List.head?_eq_getElem?]
  constructor
  · intro h; exact (nd_idx hnd h (List.getElem?_eq_getElem hj)).symm
  · rintro rfl; exact List.getElem?_eq_getElem hj
theorem last_idx {M : List V} (hnd : M.Nodup) {j : ℕ} (hj : j < M.length) :
    M.getLast? = some M[j] ↔ j = M.length - 1 := by
  rw [List.getLast?_eq_getElem?]
  constructor
  · intro h; exact (nd_idx hnd h (List.getElem?_eq_getElem hj)).symm
  · intro h; subst h; exact List.getElem?_eq_getElem hj
theorem hole_of_apex {x : V} {M : List V} (hM : Main.IsInducedPath G M) (h3 : 3 ≤ M.length)
    (hx : x ∉ M) (hadj : ∀ w ∈ M, G.Adj x w ↔ M.head? = some w ∨ M.getLast? = some w) :
    Main.IsHole G (x :: M) := by
  have hnd := hM.2.1
  refine ⟨by simp; omega, List.nodup_cons.2 ⟨hx, hnd⟩, ?_⟩
  intro i j
  simp only [List.get_eq_getElem]
  have hi := i.2
  have hj := j.2
  simp only [List.length_cons] at hi hj ⊢
  rw [mod_iff hi hj, mod_iff hj hi]
  rcases i with ⟨_ | i, hi'⟩ <;> rcases j with ⟨_ | j, hj'⟩ <;>
    simp only [List.length_cons] at hi' hj' <;> dsimp only at hi hj ⊢
  · simp; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hadj _ (List.getElem_mem _), head_idx hnd, last_idx hnd]
    simp only [and_true, true_and]; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, hadj _ (List.getElem_mem _), head_idx hnd, last_idx hnd]
    simp only [and_true, true_and]; omega
  · simp only [List.getElem_cons_succ]
    rw [ip_adj hM (List.getElem?_eq_getElem (by simp at hi'; omega))
      (List.getElem?_eq_getElem (by simp at hj'; omega))]
    omega
theorem path_in {X : Set V} (hX : Main.IsConnectedSet G X) {u v : V} (hu : u ∈ X) (hv : v ∈ X) :
    ∃ p : List V, Main.IsInducedPath G p ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ z ∈ p, z ∈ X :=
  path_of_reach G X hu hv (hX u hu v hv)
theorem conn_single (v : V) : Main.IsConnectedSet G {v} := by
  intro u hu w hw
  simp at hu hw; subst hu; subst hw; rfl
theorem gl_snoc (l : List V) (y : V) : (l ++ [y]).getLast? = some y := by simp
theorem gl_cons_app (x : V) (l : List V) (y : V) : (x :: (l ++ [y])).getLast? = some y :=
  gl_snoc (x :: l) y
theorem last_tail {v b : V} {P : List V} (h : (v :: P).getLast? = some b) (hne : P ≠ []) :
    P.getLast? = some b := by
  obtain ⟨x, P'', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.getLast?_cons_cons] at h; exact h
end h114
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S13CL
open StrongPerfectGraph
section l115a
variable {V : Type*}
theorem take_mid (v x : V) (pre rest : List V) :
    (v :: (pre ++ x :: rest)).take (pre.length + 2) = v :: (pre ++ [x]) := by
  simp [List.take_append]
theorem split_first {P : V → Prop} : ∀ (E : List V), (∃ x ∈ E, P x) →
    ∃ pre x rest, E = pre ++ x :: rest ∧ P x ∧ ∀ y ∈ pre, ¬ P y
  | [], h => by simp at h
  | a :: E, h => by
    classical
    by_cases ha : P a
    · exact ⟨[], a, E, rfl, ha, by simp⟩
    · obtain ⟨x, hx, hPx⟩ := h
      have : ∃ x ∈ E, P x := by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hPx ha
        · exact ⟨x, hx, hPx⟩
      obtain ⟨pre, y, rest, hE, hy, hpre⟩ := split_first E this
      refine ⟨a :: pre, y, rest, by simp [hE], hy, ?_⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ha
      · exact hpre z hz
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem two2c (hG : Main.IsBerge G) {X : Set V} (hX : Main.IsConnectedSet G X) {T : List V}
    (hT : Main.IsInducedPath Gᶜ T) (hodd : Odd (T.length - 1)) (h3 : 3 ≤ T.length)
    (hTX : ∀ x ∈ T, x ∉ X) {u z : V} (hu : T.head? = some u) (hz : T.getLast? = some z)
    (huX : ∀ x ∈ X, ¬ G.Adj u x) (hzX : ∀ x ∈ X, ¬ G.Adj z x)
    (hint : ∀ x ∈ T, x ≠ u → x ≠ z → ∃ f ∈ X, G.Adj x f)
    {w : V} (hwT : w ∉ T) (hwX : w ∉ X) (hwX' : ∀ x ∈ X, ¬ G.Adj w x)
    (hwint : ∀ x ∈ T, x ≠ u → x ≠ z → G.Adj w x) : False := by
  have hnd := hT.2.1
  have hu0 : T[0]? = some u := by rw [← List.head?_eq_getElem?]; exact hu
  have hzl : T[T.length - 1]? = some z := by rw [← List.getLast?_eq_getElem?]; exact hz
  have hcU : ∀ y ∈ T, (∀ x ∈ X, ¬ G.Adj y x) → Main.IsCompleteTo Gᶜ y X := by
    intro y hy hyX x hx
    rw [SimpleGraph.compl_adj]
    exact ⟨fun h => hTX y hy (h ▸ hx), hyX x hx⟩
  have hXc : Main.IsConnectedSet Gᶜᶜ X := by rw [compl_compl]; exact hX
  have hno : ¬ SPGT.HasCompleteEdge Gᶜ X T := by
    rintro ⟨j, a, b, ha, hb, haX, hbX⟩
    have hbl := lt_of_get hb
    have key : ∀ y j, T[j]? = some y → 0 < j → j + 1 < T.length →
        Main.IsCompleteTo Gᶜ y X → False := by
      intro y j hy hj0 hj1 hyX
      have hyT := mem_of_get hy
      have hyu : y ≠ u := by
        rintro rfl; have := nd_idx hnd hy hu0; omega
      have hyz : y ≠ z := by
        rintro rfl; have := nd_idx hnd hy hzl; omega
      obtain ⟨f, hf, hyf⟩ := hint y hyT hyu hyz
      exact ((SimpleGraph.compl_adj G y f).1 (hyX f hf)).2 hyf
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact key b 1 hb (by omega) (by omega) hbX
    · exact key a j ha h0 (by omega) haX
  have hwc : Main.IsCompleteTo Gᶜ w X := by
    intro x hx
    rw [SimpleGraph.compl_adj]
    exact ⟨fun h => hwX (h ▸ hx), hwX' x hx⟩
  obtain ⟨p, ⟨j, hj0, hj1, hp⟩, hwp⟩ := SPGT.Tools.lemma_2_2 Gᶜ (berge_compl hG) X hXc T hT hTX
    hodd u z hu hz (hcU u (List.mem_of_mem_head? hu) huX)
    (hcU z (List.mem_of_getLast? hz) hzX) hno w hwc
  have hpT := mem_of_get hp
  have hpu : p ≠ u := by
    rintro rfl; have := nd_idx hnd hp hu0; omega
  have hpz : p ≠ z := by
    rintro rfl; have := nd_idx hnd hp hzl; omega
  exact ((SimpleGraph.compl_adj G w p).1 hwp).2 (hwint p hpT hpu hpz)
theorem nine_core (hG : Main.IsBerge G) {X : Set V} (hX : Main.IsConnectedSet G X)
    {v s t e w z : V} {qs : List V}
    (hL1 : Main.IsInducedPath Gᶜ (v :: (qs ++ [z]))) (hk : Odd qs.length)
    (hsL : s ∉ v :: (qs ++ [z])) (hsv : ¬ G.Adj s v) (hsq : ∀ x ∈ qs, G.Adj s x) (hsz : G.Adj s z)
    (htL : t ∉ v :: (qs ++ [z])) (htv : ¬ G.Adj t v) (htq : ∀ x ∈ qs, G.Adj t x)
    (heL : e ∉ v :: (qs ++ [z])) (het : e ≠ t) (het' : ¬ G.Adj e t) (hev : G.Adj e v)
    (heq : ∀ x ∈ qs, G.Adj e x)
    (hwL : w ∉ v :: (qs ++ [z])) (hws : w ≠ s) (hwe : w ≠ e) (hwt : G.Adj w t)
    (hwv : G.Adj w v) (hwq : ∀ x ∈ qs, G.Adj w x)
    (hsX : s ∉ X) (hsX' : ∀ f ∈ X, ¬ G.Adj s f) (heX : e ∉ X) (heX' : ∀ f ∈ X, ¬ G.Adj e f)
    (hwX : w ∉ X) (hwX' : ∀ f ∈ X, ¬ G.Adj w f) (hzX : z ∉ X) (hzX' : ∀ f ∈ X, ¬ G.Adj z f)
    (hvX : v ∉ X) (hvX' : ∃ f ∈ X, G.Adj v f) (htX : t ∉ X) (htX' : ∃ f ∈ X, G.Adj t f)
    (hqX : ∀ x ∈ qs, x ∉ X) : False := by
  classical
  obtain ⟨pre, x, rest, hE, hxP, hpre⟩ := split_first (P := fun y => ∀ f ∈ X, ¬ G.Adj y f)
    (qs ++ [z]) ⟨z, by simp, hzX'⟩
  have hpre' : ∀ y ∈ pre, ∃ f ∈ X, G.Adj y f := by
    intro y hy
    have := hpre y hy
    push Not at this
    exact this
  have hpreq : ∀ y ∈ pre, y ∈ qs := by
    intro y hy
    have : y ∈ qs ++ [z] := by rw [hE]; exact List.mem_append_left _ hy
    rcases List.mem_append.1 this with h | h
    · exact h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      subst h
      obtain ⟨f, hf, hfa⟩ := hpre' y hy
      exact absurd hfa (hzX' f hf)
  have hxE : x ∈ qs ++ [z] := by rw [hE]; simp
  have hxX : x ∉ X := by
    rcases List.mem_append.1 hxE with h | h
    · exact hqX x h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rw [h]; exact hzX
  have hP : Main.IsInducedPath Gᶜ (v :: (pre ++ [x])) := by
    have := ip_take hL1 (n := pre.length + 2) (by omega)
    rw [hE, take_mid] at this; exact this
  have hnd := hP.2.1
  have hsub : ∀ y ∈ v :: (pre ++ [x]), y ∈ v :: (qs ++ [z]) := by
    intro y hy
    rw [hE]
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hy ⊢
    tauto
  have hvP : ∀ y ∈ pre ++ [x], y ≠ v := by
    intro y hy h
    subst h
    exact (List.nodup_cons.1 hnd).1 hy
  rcases Nat.even_or_odd pre.length with hev' | hod
  · 
    have hxq : x ∈ qs := by
      rcases List.mem_append.1 hxE with h | h
      · exact h
      · exfalso
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        subst h
        have hndE : (qs ++ [x]).Nodup := (List.nodup_cons.1 hL1.2.1).2
        have i1 : (qs ++ [x])[pre.length]? = some x := by rw [hE]; simp
        have i2 : (qs ++ [x])[qs.length]? = some x := by simp
        have := nd_idx hndE i1 i2
        rw [this] at hev'
        exact (Nat.not_even_iff_odd.2 hk) hev'
    have hPq : ∀ y ∈ pre ++ [x], y ∈ qs := by
      intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact hpreq y h
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rw [h]; exact hxq
    have hT1 : Main.IsInducedPath Gᶜ (t :: v :: (pre ++ [x])) := by
      refine ip_cons hP (fun h => htL (hsub t h)) (fun y hy => ?_)
      simp only [List.head?_cons, Option.some_inj, SimpleGraph.compl_adj]
      rcases List.mem_cons.1 hy with rfl | hy
      · exact iff_of_true ⟨fun h => htL (h ▸ List.mem_cons_self), htv⟩ rfl
      · exact iff_of_false (fun h => h.2 (htq y (hPq y hy))) (fun h => hvP y hy h.symm)
    have hT : Main.IsInducedPath Gᶜ (e :: t :: v :: (pre ++ [x])) := by
      refine ip_cons hT1 ?_ (fun y hy => ?_)
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact het h
        · exact heL (hsub e h)
      · simp only [List.head?_cons, Option.some_inj, SimpleGraph.compl_adj]
        rcases List.mem_cons.1 hy with rfl | hy
        · exact iff_of_true ⟨het, het'⟩ rfl
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact iff_of_false (fun h => h.2 hev) (fun h => htL (h ▸ List.mem_cons_self))
          · exact iff_of_false (fun h => h.2 (heq y (hPq y hy)))
              (fun h => htL (h ▸ hsub y (List.mem_cons_of_mem _ hy)))
    refine two2c hG hX hT ?_ (by simp) ?_ rfl (gl_snoc (e :: t :: v :: pre) x) heX' hxP ?_ ?_ hwX
      hwX' ?_
    · have : (e :: t :: v :: (pre ++ [x])).length - 1 = pre.length + 3 := by simp
      rw [this]; obtain ⟨m, hm⟩ := hev'; exact ⟨m + 1, by omega⟩
    · intro y hy
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | hy | rfl
      · exact heX
      · exact htX
      · exact hvX
      · exact hqX y (hpreq y hy)
      · exact hxX
    · intro y hy hye hyx
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | hy | rfl
      · exact absurd rfl hye
      · exact htX'
      · exact hvX'
      · exact hpre' y hy
      · exact absurd rfl hyx
    · intro h
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
      rcases h with h | h | h | h | h
      · exact hwe h
      · exact (hwt.ne h)
      · exact hwL (h ▸ List.mem_cons_self)
      · exact hwL (List.mem_cons_of_mem _ (List.mem_append_left _ (hpreq w h)))
      · exact hwL (List.mem_cons_of_mem _ (List.mem_append_left _ (h ▸ hxq)))
    · intro y hy hye hyx
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | hy | rfl
      · exact absurd rfl hye
      · exact hwt
      · exact hwv
      · exact hwq y (hpreq y hy)
      · exact absurd rfl hyx
  · 
    have hT : Main.IsInducedPath Gᶜ (s :: v :: (pre ++ [x])) := by
      refine ip_cons hP (fun h => hsL (hsub s h)) (fun y hy => ?_)
      simp only [List.head?_cons, Option.some_inj, SimpleGraph.compl_adj]
      rcases List.mem_cons.1 hy with rfl | hy
      · exact iff_of_true ⟨fun h => hsL (h ▸ List.mem_cons_self), hsv⟩ rfl
      · refine iff_of_false (fun h => h.2 ?_) (fun h => hvP y hy h.symm)
        rcases List.mem_append.1 hy with h | h
        · exact hsq y (hpreq y h)
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
          subst h
          rcases List.mem_append.1 hxE with h | h
          · exact hsq y h
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rw [h]; exact hsz
    refine two2c hG hX hT ?_ (by simp) ?_ rfl (gl_snoc (s :: v :: pre) x) hsX' hxP ?_ ?_ hwX
      hwX' ?_
    · have : (s :: v :: (pre ++ [x])).length - 1 = pre.length + 2 := by simp
      rw [this]; obtain ⟨m, hm⟩ := hod; exact ⟨m + 1, by omega⟩
    · intro y hy
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | hy | rfl
      · exact hsX
      · exact hvX
      · exact hqX y (hpreq y hy)
      · exact hxX
    · intro y hy hys hyx
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | hy | rfl
      · exact absurd rfl hys
      · exact hvX'
      · exact hpre' y hy
      · exact absurd rfl hyx
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact hws h
      · exact hwL (hsub w h)
    · intro y hy hys hyx
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | hy | rfl
      · exact absurd rfl hys
      · exact hwv
      · exact hwq y (hpreq y hy)
      · exact absurd rfl hyx
end l115a
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S13CL
open StrongPerfectGraph
section l115b
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem even_of_apex (hG : Main.IsBerge G) {v z c : V} {qs : List V} (hq1 : 1 ≤ qs.length)
    (hL : Main.IsInducedPath Gᶜ (v :: (qs ++ [z]))) (hcL : c ∉ v :: (qs ++ [z]))
    (hcv : ¬ G.Adj c v) (hcz : ¬ G.Adj c z) (hcq : ∀ x ∈ qs, G.Adj c x) :
    Even (qs.length + 1) := by
  have hnd := hL.2.1
  have hv : v ∉ qs ++ [z] := (List.nodup_cons.1 hnd).1
  have hz : z ∉ qs := fun h => (List.nodup_append.1 (List.nodup_cons.1 hnd).2).2.2 z h z
    (by simp) rfl
  have := list_apex (berge_compl hG) hL (by simp; omega) rfl (gl_cons_app v qs z) hcL ?_
  · have hl : (v :: (qs ++ [z])).length - 1 = qs.length + 1 := by simp
    rwa [hl] at this
  · intro w hw
    rw [SimpleGraph.compl_adj]
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | hw | rfl
    · exact iff_of_true ⟨fun h => hcL (h ▸ List.mem_cons_self), hcv⟩ (Or.inl rfl)
    · refine iff_of_false (fun h => h.2 (hcq w hw)) ?_
      rintro (rfl | rfl)
      · exact hv (List.mem_append_left _ hw)
      · exact hz hw
    · exact iff_of_true ⟨fun h => hcL (h ▸ by simp), hcz⟩ (Or.inr rfl)
theorem six_gen (hG : Main.IsBerge G) {v z y c : V} {qs : List V} (hq1 : 1 ≤ qs.length)
    (hL : Main.IsInducedPath Gᶜ (v :: (qs ++ [z]))) (hyL : y ∉ v :: (qs ++ [z]))
    (hyv : G.Adj v y) (hyq : ∀ x ∈ qs, G.Adj x y) (hyz : ¬ G.Adj z y)
    (hcL : c ∉ v :: (qs ++ [z])) (hcy : c ≠ y) (hcv : ¬ G.Adj c v) (hcy' : ¬ G.Adj c y)
    (hcq : ∀ x ∈ qs, G.Adj c x) (hcz : G.Adj c z) : Even (qs.length + 2) := by
  have hnd := hL.2.1
  have hv : v ∉ qs ++ [z] := (List.nodup_cons.1 hnd).1
  have hz : z ∉ qs := fun h => (List.nodup_append.1 (List.nodup_cons.1 hnd).2).2.2 z h z
    (by simp) rfl
  have hL' : Main.IsInducedPath Gᶜ (v :: ((qs ++ [z]) ++ [y])) := by
    refine ip_snoc hL hyL (fun x hx => ?_)
    rw [gl_cons_app, SimpleGraph.compl_adj, Option.some_inj]
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact iff_of_false (fun h => h.2 hyv) (fun h => hv (h ▸ by simp))
    · exact iff_of_false (fun h => h.2 (hyq x hx)) (fun h => hz (h ▸ hx))
    · exact iff_of_true ⟨fun h => hyL (h ▸ by simp), hyz⟩ rfl
  have hcL' : c ∉ v :: ((qs ++ [z]) ++ [y]) := by
    intro h
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
    rcases h with h | (h | h) | h
    · exact hcL (h ▸ List.mem_cons_self)
    · exact hcL (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    · exact hcL (h ▸ by simp)
    · exact hcy h
  have := even_of_apex hG (qs := qs ++ [z]) (by simp) hL' hcL' hcv hcy' (fun x hx => by
    rcases List.mem_append.1 hx with h | h
    · exact hcq x h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rw [h]; exact hcz)
  simpa using this
theorem ip4 {x0 x1 x2 x3 : V} (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3)
    (n02 : ¬ G.Adj x0 x2) (n03 : ¬ G.Adj x0 x3) (n13 : ¬ G.Adj x1 x3) :
    Main.IsInducedPath G [x0, x1, x2, x3] := by
  have d02 : x0 ≠ x2 := by rintro rfl; exact n03 h23
  have d13 : x1 ≠ x3 := by rintro rfl; exact n03 h01
  have d03 : x0 ≠ x3 := by rintro rfl; exact n13 h01.symm
  have p23 : Main.IsInducedPath G [x2, x3] := by
    refine ip_cons (ip_single x3) (by simp [h23.ne]) (fun x hx => ?_)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx; simp [h23]
  have p123 : Main.IsInducedPath G [x1, x2, x3] := by
    refine ip_cons p23 (by simp [h12.ne, d13]) (fun x hx => ?_)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · simp [h12]
    · simp [n13, h23.ne]
  refine ip_cons p123 (by simp [h01.ne, d02, d03]) (fun x hx => ?_)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · simp [h01]
  · simp [n02, h12.ne]
  · simp [n03, d13]
theorem odd5 (hG : Main.IsBerge G) {x0 x1 x2 x3 c : V} (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2)
    (h23 : G.Adj x2 x3) (n02 : ¬ G.Adj x0 x2) (n03 : ¬ G.Adj x0 x3) (n13 : ¬ G.Adj x1 x3)
    (hc0 : G.Adj c x0) (hc3 : G.Adj c x3) (nc1 : ¬ G.Adj c x1) (nc2 : ¬ G.Adj c x2) : False := by
  have hM := ip4 h01 h12 h23 n02 n03 n13
  have d02 : x0 ≠ x2 := by rintro rfl; exact n03 h23
  have d13 : x1 ≠ x3 := by rintro rfl; exact n03 h01
  have d03 : x0 ≠ x3 := by rintro rfl; exact n13 h01.symm
  have hcM : c ∉ [x0, x1, x2, x3] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
    refine ⟨hc0.ne, ?_, ?_, hc3.ne⟩
    · rintro rfl; exact n13 hc3
    · rintro rfl; exact n02 hc0.symm
  have hh := hole_of_apex hM (by simp) hcM (fun w hw => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some_inj]
    rcases hw with rfl | rfl | rfl | rfl
    · exact iff_of_true hc0 (Or.inl rfl)
    · exact iff_of_false nc1 (by rintro (h | h); exact h01.ne h; exact d13 h.symm)
    · exact iff_of_false nc2 (by rintro (h | h); exact d02 h; exact h23.ne h.symm)
    · exact iff_of_true hc3 (Or.inr rfl))
  have h5 := hG.1 _ hh
  simp at h5
  revert h5; decide
theorem min_path {F : Set V} (hF : Main.IsConnectedSet G F) {c d fa fb : V} (hfa : fa ∈ F)
    (hfb : fb ∈ F) (hca : G.Adj c fa) (hdb : G.Adj d fb) :
    ∃ P f1 fn, Main.IsInducedPath G P ∧ (∀ x ∈ P, x ∈ F) ∧ P.head? = some f1 ∧
      P.getLast? = some fn ∧ G.Adj c f1 ∧ G.Adj d fn ∧ (∀ x ∈ P, x ≠ f1 → ¬ G.Adj c x) ∧
      (∀ x ∈ P, x ≠ fn → ¬ G.Adj d x) := by
  classical
  have hex' : ∃ n, ∃ P : List V, P.length = n ∧ (Main.IsInducedPath G P ∧ (∀ x ∈ P, x ∈ F) ∧
      (∃ f1, P.head? = some f1 ∧ G.Adj c f1) ∧ (∃ fn, P.getLast? = some fn ∧ G.Adj d fn)) := by
    obtain ⟨P, hP, hh, hl, hPF⟩ := path_in hF hfa hfb
    exact ⟨P.length, P, rfl, hP, hPF, ⟨fa, hh, hca⟩, ⟨fb, hl, hdb⟩⟩
  obtain ⟨P, hlen, hip, hPF, ⟨f1, hf1, hcf1⟩, ⟨fn, hfn, hdfn⟩⟩ := Nat.find_spec hex'
  have hmin : ∀ P' : List V, (Main.IsInducedPath G P' ∧ (∀ x ∈ P', x ∈ F) ∧
      (∃ f1, P'.head? = some f1 ∧ G.Adj c f1) ∧ (∃ fn, P'.getLast? = some fn ∧ G.Adj d fn)) →
      Nat.find hex' ≤ P'.length := fun P' h => Nat.find_min' hex' ⟨P', rfl, h⟩
  refine ⟨P, f1, fn, hip, hPF, hf1, hfn, hcf1, hdfn, ?_, ?_⟩
  · intro x hx hxf hcx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    have hil := lt_of_get hi
    have hi1 : 1 ≤ i := by
      rcases i with _ | i
      · rw [← List.head?_eq_getElem?, hf1] at hi; exact absurd (Option.some_inj.1 hi).symm hxf
      · omega
    have := hmin (P.drop i) ⟨ip_drop hip hil, fun y hy => hPF y (List.mem_of_mem_drop hy),
      ⟨x, by rw [List.head?_drop]; exact hi, hcx⟩,
      ⟨fn, by rw [List.getLast?_drop, if_neg (by omega)]; exact hfn, hdfn⟩⟩
    simp only [List.length_drop] at this
    omega
  · intro x hx hxf hdx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    have hil := lt_of_get hi
    have hi' : i + 1 < P.length := by
      by_contra h
      have : i = P.length - 1 := by omega
      subst this
      rw [List.getLast?_eq_getElem?, hi, Option.some_inj] at hfn
      exact hxf hfn
    have := hmin (P.take (i+1)) ⟨ip_take hip (by omega),
      fun y hy => hPF y (List.mem_of_mem_take hy),
      ⟨f1, by rw [List.head?_take, if_neg (by omega)]; exact hf1, hcf1⟩,
      ⟨x, by rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel, hi, Option.some_or],
        hdx⟩⟩
    simp only [List.length_take] at this
    omega
theorem min_antipath2 {Q Z : Set V} {v : V} (hvZ : ∀ s ∈ Z, G.Adj v s)
    (hex : ∃ M : List V, Main.IsInducedPath Gᶜ M ∧ M.head? = some v ∧ (∀ x ∈ M, x = v ∨ x ∈ Q) ∧
      ∃ y, M.getLast? = some y ∧ ∃ s ∈ Z, ¬ G.Adj y s) :
    ∃ qs y, Main.IsInducedPath Gᶜ (v :: qs) ∧ (∀ x ∈ qs, x ∈ Q) ∧ qs.getLast? = some y ∧
      (∃ s ∈ Z, ¬ G.Adj y s) ∧ (∀ x ∈ v :: qs, x ≠ y → ∀ s ∈ Z, G.Adj x s) := by
  classical
  have hex' : ∃ n, ∃ M : List V, M.length = n ∧ (Main.IsInducedPath Gᶜ M ∧ M.head? = some v ∧
      (∀ x ∈ M, x = v ∨ x ∈ Q) ∧ ∃ y, M.getLast? = some y ∧ ∃ s ∈ Z, ¬ G.Adj y s) := by
    obtain ⟨M, hM⟩ := hex; exact ⟨M.length, M, rfl, hM⟩
  obtain ⟨M, hlen, hip, hMv, hMQ, y, hy, s0, hs0, hys0⟩ := Nat.find_spec hex'
  have hmin : ∀ M' : List V, (Main.IsInducedPath Gᶜ M' ∧ M'.head? = some v ∧
      (∀ x ∈ M', x = v ∨ x ∈ Q) ∧ ∃ y, M'.getLast? = some y ∧ ∃ s ∈ Z, ¬ G.Adj y s) →
      Nat.find hex' ≤ M'.length := fun M' h => Nat.find_min' hex' ⟨M', rfl, h⟩
  have hcomp : ∀ x ∈ M, x ≠ y → ∀ s ∈ Z, G.Adj x s := by
    intro x hx hxy s hs
    by_contra hxs
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    have hil := lt_of_get hi
    have hi' : i + 1 < M.length := by
      by_contra h
      have : i = M.length - 1 := by omega
      subst this
      rw [List.getLast?_eq_getElem?, hi, Option.some_inj] at hy
      exact hxy hy
    have := hmin (M.take (i+1)) ⟨ip_take hip (by omega),
      by rw [List.head?_take, if_neg (by omega)]; exact hMv,
      fun z hz => hMQ z (List.mem_of_mem_take hz),
      ⟨x, by rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel, hi, Option.some_or],
        s, hs, hxs⟩⟩
    simp only [List.length_take] at this
    omega
  rcases M with _ | ⟨v', qs⟩
  · simp at hMv
  · simp only [List.head?_cons, Option.some_inj] at hMv
    subst hMv
    have hqs : qs ≠ [] := by
      rintro rfl
      simp only [List.getLast?_singleton, Option.some_inj] at hy
      subst hy
      exact hys0 (hvZ s0 hs0)
    have hnd := hip.2.1
    refine ⟨qs, y, hip, fun x hx => ?_, last_tail hy hqs, ⟨s0, hs0, hys0⟩, hcomp⟩
    rcases hMQ x (List.mem_cons_of_mem _ hx) with h | h
    · subst h; exact absurd hx (List.nodup_cons.1 hnd).1
    · exact h
end l115b
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S13CL
open StrongPerfectGraph
section l115c
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem fin115P (hG : Main.IsBerge G) (hS : OddPrism.IsStepConnected G A C B)
    {F : Set V} (hFconn : Main.IsConnectedSet G F) (hFS : ∀ f ∈ F, f ∉ A ∪ B ∪ C)
    (hFedges : ∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s)
    {a0 b0 : V} (hl0 : OddPrism.IsLeftStar G A C B a0) (hrs0 : OddPrism.IsRightStar G A C B b0)
    {fa fb : V} (hfa : fa ∈ F) (hfb : fb ∈ F) (ha0f : G.Adj a0 fa) (hb0f : G.Adj b0 fb)
    {a1 a2 b1 b2 : V} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (hb1 : b1 ∈ B) (hb2 : b2 ∈ B)
    (h12 : G.Adj a1 b2) (h21 : G.Adj a2 b1) (n11 : ¬ G.Adj a1 b1) (n22 : ¬ G.Adj a2 b2)
    {v : V} (hvF : v ∉ F) (hvS : v ∉ A ∪ B ∪ C)
    (hva0 : ¬ G.Adj v a0) (hvb0 : ¬ G.Adj v b0) (hvA : ∀ a ∈ A, G.Adj v a)
    (hvB : ∀ b ∈ B, G.Adj v b)
    {qs : List V} {qk : V} (hk : Odd qs.length) (hqk : qs.getLast? = some qk)
    (hLa : Main.IsInducedPath Gᶜ (v :: (qs ++ [a2])))
    (hLb : Main.IsInducedPath Gᶜ (v :: (qs ++ [b2])))
    (hqsS : ∀ x ∈ qs, x ∉ A ∪ B ∪ C) (hqsF : ∀ x ∈ qs, x ∉ F)
    (ha0q : ∀ x ∈ qs, G.Adj a0 x) (hb0q : ∀ x ∈ qs, G.Adj b0 x)
    (ha1q : ∀ x ∈ qs, G.Adj a1 x) (hb1q : ∀ x ∈ qs, G.Adj b1 x) : False := by
  have hSa : ∀ a ∈ A, a ∈ A ∪ B ∪ C := fun a h => Or.inl (Or.inl h)
  have hSb : ∀ b ∈ B, b ∈ A ∪ B ∪ C := fun b h => Or.inl (Or.inr h)
  have nF : ∀ s ∈ A ∪ B ∪ C, s ∉ F := fun s hs hf => hFS s hf hs
  have nFa : ∀ s ∈ A ∪ B ∪ C, ∀ f ∈ F, ¬ G.Adj s f := fun s hs f hf h => hFedges f hf s hs h.symm
  have hqk : qk ∈ qs := List.mem_of_getLast? hqk
  have hq1 : 1 ≤ qs.length := List.length_pos_of_mem hqk
  have a0a1 : G.Adj a0 a1 := hl0.2.1 a1 ha1
  have a0a2 : G.Adj a0 a2 := hl0.2.1 a2 ha2
  have a0b1 : ¬ G.Adj a0 b1 := hl0.2.2 b1 (Or.inl hb1)
  have a0b2 : ¬ G.Adj a0 b2 := hl0.2.2 b2 (Or.inl hb2)
  have b0b1 : G.Adj b0 b1 := hrs0.2.1 b1 hb1
  have b0b2 : G.Adj b0 b2 := hrs0.2.1 b2 hb2
  have b0a1 : ¬ G.Adj b0 a1 := hrs0.2.2 a1 (Or.inl ha1)
  have b0a2 : ¬ G.Adj b0 a2 := hrs0.2.2 a2 (Or.inl ha2)
  have ha0F : a0 ∉ F := fun h => hFedges a0 h a1 (hSa _ ha1) a0a1
  have hb0F : b0 ∉ F := fun h => hFedges b0 h b1 (hSb _ hb1) b0b1
  have hab0 : a0 ≠ b0 := ban_ne hS hl0 hrs0
  have va1 : G.Adj v a1 := hvA a1 ha1
  have vb1 : G.Adj v b1 := hvB b1 hb1
  have hva0' : v ≠ a0 := fun h => a0b1 (h ▸ vb1)
  have hvb0' : v ≠ b0 := fun h => b0a1 (h ▸ va1)
  have hb1a0 : b1 ≠ a0 := fun h => hl0.1 (h ▸ hSb _ hb1)
  have ha1b0 : a1 ≠ b0 := fun h => hrs0.1 (h ▸ hSa _ ha1)
  have ha1b1 : a1 ≠ b1 := fun h => Set.disjoint_left.1 hS.1.1 ha1 (h ▸ hb1)
  have hb1b2 : b1 ≠ b2 := fun h => n11 (h ▸ h12)
  have ha1a2 : a1 ≠ a2 := fun h => n22 (h ▸ h12)
  have ha1b2 : a1 ≠ b2 := fun h => Set.disjoint_left.1 hS.1.1 ha1 (h ▸ hb2)
  have ha2b1 : a2 ≠ b1 := fun h => Set.disjoint_left.1 hS.1.1 ha2 (h ▸ hb1)
  have a0b0 : ¬ G.Adj a0 b0 := fun h =>
    odd5 hG a0a1.symm h b0b1 (fun h => b0a1 h.symm) n11 a0b1 va1 vb1 hva0 hvb0
  have hdisj : ∀ f ∈ F, G.Adj a0 f → G.Adj b0 f → False := fun f hf h1 h2 =>
    odd5 hG a0a1 h12 b0b2.symm a0b2 a0b0 (fun h => b0a1 h.symm) h1.symm h2.symm
      (fun h => nFa _ (hSa _ ha1) f hf h.symm) (fun h => nFa _ (hSb _ hb2) f hf h.symm)
  obtain ⟨P, f1, fn, hP, hPF, hf1, hfn, ha0f1, hb0fn, ha0P, hb0P⟩ :=
    min_path hFconn hfa hfb ha0f hb0f
  have hf1P : f1 ∈ P := List.mem_of_mem_head? hf1
  have hfnP : fn ∈ P := List.mem_of_getLast? hfn
  have hf1n : f1 ≠ fn := fun h => hdisj f1 (hPF f1 hf1P) ha0f1 (h ▸ hb0fn)
  have hn2 : 2 ≤ P.length := two_le_of_ne hf1 hfn hf1n
  have hnd := hP.2.1
  have hP0 : P[0]? = some f1 := by rw [← List.head?_eq_getElem?]; exact hf1
  have hPl : P[P.length - 1]? = some fn := by rw [← List.getLast?_eq_getElem?]; exact hfn
  have hPb0 : Main.IsInducedPath G (P ++ [b0]) := by
    refine ip_snoc hP (fun h => hb0F (hPF b0 h)) (fun x hx => ?_)
    rw [hfn, Option.some_inj]
    constructor
    · intro h; by_contra hne; exact hb0P x hx (Ne.symm hne) h.symm
    · rintro rfl; exact hb0fn.symm
  have hPb0b1 : Main.IsInducedPath G ((P ++ [b0]) ++ [b1]) := by
    refine ip_snoc hPb0 ?_ (fun x hx => ?_)
    · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨fun h => nF _ (hSb _ hb1) (hPF b1 h), fun h => hrs0.1 (h ▸ hSb _ hb1)⟩
    · rw [gl_snoc, Option.some_inj]
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with hx | rfl
      · exact iff_of_false (fun h => hFedges x (hPF x hx) b1 (hSb _ hb1) h)
          (fun h => hb0F (h ▸ hPF x hx))
      · exact iff_of_true b0b1 rfl
  have hhead : ∀ l : List V, (P ++ l).head? = some f1 := by
    intro l; rw [List.head?_append, hf1, Option.some_or]
  have hev : Even P.length := by
    have hM : Main.IsInducedPath G (((P ++ [b0]) ++ [b1]) ++ [a2]) := by
      refine ip_snoc hPb0b1 ?_ (fun x hx => ?_)
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
        refine ⟨⟨fun h => nF _ (hSa _ ha2) (hPF a2 h), fun h => hrs0.1 (h ▸ hSa _ ha2)⟩,
          fun h => h21.ne h⟩
      · rw [gl_snoc, Option.some_inj]
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with (hx | rfl) | rfl
        · exact iff_of_false (fun h => hFedges x (hPF x hx) a2 (hSa _ ha2) h)
            (fun h => nF _ (hSb _ hb1) (h ▸ hPF x hx))
        · exact iff_of_false b0a2 (fun h => hrs0.1 (h ▸ hSb _ hb1))
        · exact iff_of_true h21.symm rfl
    have ha0M : a0 ∉ ((P ++ [b0]) ++ [b1]) ++ [a2] := by
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨⟨⟨fun h => ha0F (hPF a0 h), hab0⟩, fun h => hl0.1 (h ▸ hSb _ hb1)⟩,
        fun h => hl0.1 (h ▸ hSa _ ha2)⟩
    have := list_apex hG hM (by simp <;> omega) (by rw [List.append_assoc, List.append_assoc]; exact hhead _)
      (gl_snoc _ _) ha0M (fun w hw => by
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
        rcases hw with ((hw | rfl) | rfl) | rfl
        · constructor
          · intro h; by_contra hne; push Not at hne; exact ha0P w hw hne.1 h
          · rintro (rfl | rfl)
            · exact ha0f1
            · exact absurd (hPF _ hw) (nF _ (hSa _ ha2))
        · exact iff_of_false a0b0 (fun hh => hh.elim (fun h => hb0F (h ▸ hPF f1 hf1P)) (fun h => hrs0.1 (h ▸ hSa _ ha2)))
        · exact iff_of_false a0b1 (fun hh => hh.elim (fun h => nF _ (hSb _ hb1) (h ▸ hPF f1 hf1P)) (fun h => ha2b1 h.symm))
        · exact iff_of_true a0a2 (Or.inr rfl))
    have hl : (((P ++ [b0]) ++ [b1]) ++ [a2]).length - 1 = P.length + 2 := by simp
    rw [hl] at this
    obtain ⟨m, hm⟩ := this
    exact ⟨m - 1, by omega⟩
  have ha0P' : Main.IsInducedPath G (a0 :: (P ++ [b0])) := by
    refine ip_cons hPb0 ?_ (fun x hx => ?_)
    · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨fun h => ha0F (hPF a0 h), hab0⟩
    · rw [hhead, Option.some_inj]
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with hx | rfl
      · constructor
        · intro h; by_contra hne; exact ha0P x hx (Ne.symm hne) h
        · rintro rfl; exact ha0f1
      · exact iff_of_false a0b0 (fun h => hb0F (h ▸ hPF f1 hf1P))
  have hmv : ∃ x ∈ P, G.Adj v x := by
    by_contra hno
    push Not at hno
    have hM1 : Main.IsInducedPath G (a0 :: ((P ++ [b0]) ++ [b1])) := by
      refine ip_cons hPb0b1 ?_ (fun x hx => ?_)
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨⟨fun h => ha0F (hPF a0 h), hab0⟩, fun h => hl0.1 (h ▸ hSb _ hb1)⟩
      · rw [List.append_assoc, hhead, Option.some_inj]
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with (hx | rfl) | rfl
        · constructor
          · intro h; by_contra hne; exact ha0P x hx (Ne.symm hne) h
          · rintro rfl; exact ha0f1
        · exact iff_of_false a0b0 (fun h => hb0F (h ▸ hPF f1 hf1P))
        · exact iff_of_false a0b1 (fun h => nF _ (hSb _ hb1) (h ▸ hPF f1 hf1P))
    have hM2 : Main.IsInducedPath G (a1 :: a0 :: ((P ++ [b0]) ++ [b1])) := by
      refine ip_cons hM1 ?_ (fun x hx => ?_)
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨fun h => hl0.1 (h ▸ hSa _ ha1), ⟨fun h => nF _ (hSa _ ha1) (hPF a1 h), ha1b0⟩,
          ha1b1⟩
      · simp only [List.head?_cons, Option.some_inj]
        simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | (hx | rfl) | rfl
        · exact iff_of_true a0a1.symm rfl
        · exact iff_of_false (fun h => nFa _ (hSa _ ha1) x (hPF x hx) h)
            (fun h => ha0F (h ▸ hPF x hx))
        · exact iff_of_false (fun h => b0a1 h.symm) hab0
        · exact iff_of_false n11 (fun h => hl0.1 (h ▸ hSb _ hb1))
    have hvM : v ∉ a1 :: a0 :: ((P ++ [b0]) ++ [b1]) := by
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨fun h => hvS (h ▸ hSa _ ha1), hva0', ⟨fun h => hvF (hPF v h), hvb0'⟩,
        fun h => hvS (h ▸ hSb _ hb1)⟩
    have := list_apex hG hM2 (by simp) rfl (gl_cons_app a1 (a0 :: (P ++ [b0])) b1) hvM
      (fun w hw => by
        simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hw
        rcases hw with rfl | rfl | (hw | rfl) | rfl
        · exact iff_of_true va1 (Or.inl rfl)
        · exact iff_of_false hva0 (fun hh => hh.elim (fun h => hl0.1 (h ▸ hSa _ ha1)) (fun h => hl0.1 (h ▸ hSb _ hb1)))
        · exact iff_of_false (hno w hw) (fun hh => hh.elim (fun h => nF _ (hSa _ ha1) (h ▸ hPF w hw)) (fun h => nF _ (hSb _ hb1) (h ▸ hPF w hw)))
        · exact iff_of_false hvb0 (fun hh => hh.elim (fun h => hrs0.1 (h ▸ hSa _ ha1)) (fun h => hrs0.1 (h ▸ hSb _ hb1)))
        · exact iff_of_true vb1 (Or.inr rfl))
    have hl : (a1 :: a0 :: ((P ++ [b0]) ++ [b1])).length - 1 = P.length + 3 := by simp
    rw [hl] at this
    obtain ⟨m, hm⟩ := this
    obtain ⟨m', hm'⟩ := hev
    omega
  have hqkS := hqsS qk hqk
  have hmq : ∃ x ∈ P, G.Adj qk x := by
    by_contra hno
    push Not at hno
    have hqM : qk ∉ a0 :: (P ++ [b0]) := by
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨fun h => (ha0q qk hqk).ne h.symm, fun h => hqsF qk hqk (hPF qk h),
        fun h => (hb0q qk hqk).ne h.symm⟩
    have := list_apex hG ha0P' (by simp <;> omega) rfl (gl_cons_app a0 P b0) hqM (fun w hw => by
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | hw | rfl
      · exact iff_of_true (ha0q qk hqk).symm (Or.inl rfl)
      · exact iff_of_false (hno w hw) (fun hh => hh.elim (fun h => ha0F (h ▸ hPF w hw)) (fun h => hb0F (h ▸ hPF w hw)))
      · exact iff_of_true (hb0q qk hqk).symm (Or.inr rfl))
    have hl : (a0 :: (P ++ [b0])).length - 1 = P.length + 1 := by simp
    rw [hl] at this
    obtain ⟨m, hm⟩ := this
    obtain ⟨m', hm'⟩ := hev
    omega
  have notin : ∀ y, y ∉ F → (∀ x ∈ qs, G.Adj y x) → y ≠ v → ∀ z, y ≠ z →
      y ∉ v :: (qs ++ [z]) := by
    intro y hyF hyq hyv z hyz h
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h
    · exact hyv h
    · exact (hyq y h).ne rfl
    · exact hyz h
  have notinS : ∀ y ∈ A ∪ B ∪ C, ∀ z, y ≠ z → y ∉ v :: (qs ++ [z]) := by
    intro y hy z hyz h
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h
    · exact hvS (h ▸ hy)
    · exact hqsS y h hy
    · exact hyz h
  have key : ∀ i j x y, P[i]? = some x → G.Adj v x → P[j]? = some y → G.Adj qk y →
      (i = 0 ∧ j = P.length - 1) ∨ (i = P.length - 1 ∧ j = 0) := by
    intro i j x y hx hvx hy hqy
    have hil := lt_of_get hx
    have hjl := lt_of_get hy
    by_contra hcon
    rcases Nat.lt_or_ge (max i j) (P.length - 1) with hmx | hmx
    · 
      set m := max i j + 1 with hm
      have hF' : Main.IsConnectedSet G {z | z ∈ P.take m} := conn_of_ip (ip_take hP (by omega))
      have hsub : ∀ z ∈ P.take m, z ∈ P := fun z hz => List.mem_of_mem_take hz
      have hntk : ∀ z ∈ P.take m, z ≠ fn := by
        intro z hz hzf
        obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hz
        rw [List.getElem?_take] at ht
        split_ifs at ht with htm
        · subst hzf; have := nd_idx hnd ht hPl; omega
      have hin : ∀ t z, P[t]? = some z → t < m → z ∈ P.take m := by
        intro t z ht htm
        apply List.mem_iff_getElem?.2
        exact ⟨t, by rw [List.getElem?_take, if_pos htm]; exact ht⟩
      exact nine_core hG hF' (v := v) (s := b0) (t := a0) (e := b1) (w := a1) (z := b2) hLb hk
        (notin b0 hb0F hb0q hvb0'.symm b2 (fun h => hrs0.1 (h ▸ hSb _ hb2)))
        (fun h => hvb0 h.symm) hb0q b0b2
        (notin a0 ha0F ha0q hva0'.symm b2 (fun h => hl0.1 (h ▸ hSb _ hb2)))
        (fun h => hva0 h.symm) ha0q
        (notinS b1 (hSb _ hb1) b2 hb1b2) hb1a0 (fun h => a0b1 h.symm) vb1.symm hb1q
        (notinS a1 (hSa _ ha1) b2 ha1b2) ha1b0 ha1b1 a0a1.symm va1.symm ha1q
        (fun h => hb0F (hPF _ (hsub _ h))) (fun f hf h => hb0P f (hsub f hf) (hntk f hf) h)
        (fun h => nF _ (hSb _ hb1) (hPF _ (hsub _ h))) (fun f hf => nFa _ (hSb _ hb1) f (hPF f (hsub f hf)))
        (fun h => nF _ (hSa _ ha1) (hPF _ (hsub _ h))) (fun f hf => nFa _ (hSa _ ha1) f (hPF f (hsub f hf)))
        (fun h => nF _ (hSb _ hb2) (hPF _ (hsub _ h))) (fun f hf => nFa _ (hSb _ hb2) f (hPF f (hsub f hf)))
        (fun h => hvF (hPF _ (hsub _ h))) ⟨x, hin i x hx (by omega), hvx⟩
        (fun h => ha0F (hPF _ (hsub _ h))) ⟨f1, hin 0 f1 hP0 (by omega), ha0f1⟩
        (fun z hz h => hqsF z hz (hPF _ (hsub _ h)))
    · have hmn : 0 < min i j := by omega
      set m := min i j with hm
      have hF' : Main.IsConnectedSet G {z | z ∈ P.drop m} := conn_of_ip (ip_drop hP (by omega))
      have hsub : ∀ z ∈ P.drop m, z ∈ P := fun z hz => List.mem_of_mem_drop hz
      have hntk : ∀ z ∈ P.drop m, z ≠ f1 := by
        intro z hz hzf
        obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hz
        rw [List.getElem?_drop] at ht
        subst hzf; have := nd_idx hnd ht hP0; omega
      have hin : ∀ t z, P[t]? = some z → m ≤ t → z ∈ P.drop m := by
        intro t z ht htm
        apply List.mem_iff_getElem?.2
        exact ⟨t - m, by rw [List.getElem?_drop, Nat.add_sub_cancel' htm]; exact ht⟩
      exact nine_core hG hF' (v := v) (s := a0) (t := b0) (e := a1) (w := b1) (z := a2) hLa hk
        (notin a0 ha0F ha0q hva0'.symm a2 (fun h => hl0.1 (h ▸ hSa _ ha2)))
        (fun h => hva0 h.symm) ha0q a0a2
        (notin b0 hb0F hb0q hvb0'.symm a2 (fun h => hrs0.1 (h ▸ hSa _ ha2)))
        (fun h => hvb0 h.symm) hb0q
        (notinS a1 (hSa _ ha1) a2 ha1a2) ha1b0 (fun h => b0a1 h.symm) va1.symm ha1q
        (notinS b1 (hSb _ hb1) a2 ha2b1.symm) hb1a0 ha1b1.symm b0b1.symm vb1.symm hb1q
        (fun h => ha0F (hPF _ (hsub _ h))) (fun f hf h => ha0P f (hsub f hf) (hntk f hf) h)
        (fun h => nF _ (hSa _ ha1) (hPF _ (hsub _ h)))
        (fun f hf => nFa _ (hSa _ ha1) f (hPF f (hsub f hf)))
        (fun h => nF _ (hSb _ hb1) (hPF _ (hsub _ h)))
        (fun f hf => nFa _ (hSb _ hb1) f (hPF f (hsub f hf)))
        (fun h => nF _ (hSa _ ha2) (hPF _ (hsub _ h)))
        (fun f hf => nFa _ (hSa _ ha2) f (hPF f (hsub f hf)))
        (fun h => hvF (hPF _ (hsub _ h))) ⟨x, hin i x hx (by omega), hvx⟩
        (fun h => hb0F (hPF _ (hsub _ h))) ⟨fn, hin (P.length - 1) fn hPl (by omega), hb0fn⟩
        (fun z hz h => hqsF z hz (hPF _ (hsub _ h)))
  obtain ⟨x0, hx0P, hvx0⟩ := hmv
  obtain ⟨y0, hy0P, hqy0⟩ := hmq
  obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.1 hx0P
  obtain ⟨j0, hj0⟩ := List.mem_iff_getElem?.1 hy0P
  rcases key i0 j0 x0 y0 hi0 hvx0 hj0 hqy0 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have hvonly : ∀ x ∈ P, G.Adj v x → x = f1 := by
      intro x hx hvx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      rcases key i j0 x y0 hi hvx hj0 hqy0 with ⟨h1, -⟩ | ⟨-, h2⟩
      · subst h1; exact Option.some_inj.1 (hi.symm.trans hP0)
      · omega
    have hx0 : x0 = f1 := by rw [e1, hP0] at hi0; exact (Option.some_inj.1 hi0).symm
    have hvf1 : G.Adj v f1 := hx0 ▸ hvx0
    have hvM : v ∉ (P ++ [b0]) ++ [b1] := by
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨⟨fun h => hvF (hPF v h), hvb0'⟩, fun h => hvS (h ▸ hSb _ hb1)⟩
    have := list_apex hG hPb0b1 (by simp <;> omega) (by rw [List.append_assoc]; exact hhead _)
      (gl_snoc _ _) hvM (fun w hw => by
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
        rcases hw with (hw | rfl) | rfl
        · constructor
          · intro h; exact Or.inl (hvonly w hw h)
          · rintro (rfl | rfl)
            · exact hvf1
            · exact absurd (hPF _ hw) (nF _ (hSb _ hb1))
        · exact iff_of_false hvb0 (fun hh => hh.elim (fun h => hb0F (h ▸ hPF f1 hf1P)) (fun h => hrs0.1 (h ▸ hSb _ hb1)))
        · exact iff_of_true vb1 (Or.inr rfl))
    have hl : ((P ++ [b0]) ++ [b1]).length - 1 = P.length + 1 := by simp
    rw [hl] at this
    obtain ⟨m, hm⟩ := this
    obtain ⟨m', hm'⟩ := hev
    omega
  · have hvonly : ∀ x ∈ P, G.Adj v x → x = fn := by
      intro x hx hvx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      rcases key i j0 x y0 hi hvx hj0 hqy0 with ⟨-, h1⟩ | ⟨h2, -⟩
      · omega
      · subst h2; exact Option.some_inj.1 (hi.symm.trans hPl)
    have hx0 : x0 = fn := by rw [e1, hPl] at hi0; exact (Option.some_inj.1 hi0).symm
    have hvfn : G.Adj v fn := hx0 ▸ hvx0
    have hPv : Main.IsInducedPath G (P ++ [v]) := by
      refine ip_snoc hP (fun h => hvF (hPF v h)) (fun x hx => ?_)
      rw [hfn, Option.some_inj]
      constructor
      · intro h; exact (hvonly x hx h.symm).symm
      · rintro rfl; exact hvfn.symm
    have hPva1 : Main.IsInducedPath G ((P ++ [v]) ++ [a1]) := by
      refine ip_snoc hPv ?_ (fun x hx => ?_)
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨fun h => nF _ (hSa _ ha1) (hPF a1 h), fun h => hvS (h ▸ hSa _ ha1)⟩
      · rw [gl_snoc, Option.some_inj]
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with hx | rfl
        · exact iff_of_false (fun h => hFedges x (hPF x hx) a1 (hSa _ ha1) h)
            (fun h => hvF (h ▸ hPF x hx))
        · exact iff_of_true va1 rfl
    have ha0M : a0 ∉ (P ++ [v]) ++ [a1] := by
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨⟨fun h => ha0F (hPF a0 h), hva0'.symm⟩, fun h => hl0.1 (h ▸ hSa _ ha1)⟩
    have := list_apex hG hPva1 (by simp <;> omega) (by rw [List.append_assoc]; exact hhead _)
      (gl_snoc _ _) ha0M (fun w hw => by
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
        rcases hw with (hw | rfl) | rfl
        · constructor
          · intro h; by_contra hne; push Not at hne; exact ha0P w hw hne.1 h
          · rintro (rfl | rfl)
            · exact ha0f1
            · exact absurd (hPF _ hw) (nF _ (hSa _ ha1))
        · exact iff_of_false (fun h => hva0 h.symm) (fun hh => hh.elim (fun h => hvF (h ▸ hPF f1 hf1P)) (fun h => hvS (h ▸ hSa _ ha1)))
        · exact iff_of_true a0a1 (Or.inr rfl))
    have hl : ((P ++ [v]) ++ [a1]).length - 1 = P.length + 1 := by simp
    rw [hl] at this
    obtain ⟨m, hm⟩ := this
    obtain ⟨m', hm'⟩ := hev
    omega
end l115c
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S13CL
open StrongPerfectGraph
section l115d
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem final115 (hG : Main.IsBerge G) (hS : OddPrism.IsStepConnected G A C B)
    {F : Set V} (hFconn : Main.IsConnectedSet G F) (hFS : ∀ f ∈ F, f ∉ A ∪ B ∪ C)
    (hFedges : ∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s)
    {a0 b0 : V} (hl0 : OddPrism.IsLeftStar G A C B a0) (hrs0 : OddPrism.IsRightStar G A C B b0)
    {fa fb : V} (hfa : fa ∈ F) (hfb : fb ∈ F) (ha0f : G.Adj a0 fa) (hb0f : G.Adj b0 fb)
    {v : V} (hvF : v ∉ F) (hvS : v ∉ A ∪ B ∪ C)
    (hva0 : ¬ G.Adj v a0) (hvb0 : ¬ G.Adj v b0) (hvA : ∀ a ∈ A, G.Adj v a)
    (hvB : ∀ b ∈ B, G.Adj v b)
    {Q : Set V} (hQS : ∀ q ∈ Q, q ∉ A ∪ B ∪ C) (hQF : ∀ q ∈ Q, q ∉ F)
    (ha0Q : ∀ q ∈ Q, G.Adj a0 q) (hb0Q : ∀ q ∈ Q, G.Adj b0 q)
    (hQc : Main.IsConnectedSet Gᶜ (insert v Q))
    (hQAB : ∃ q ∈ Q, ∃ x ∈ A ∪ B, ¬ G.Adj q x)
    (hQnb : ∀ q ∈ Q, (∃ a ∈ A, G.Adj q a) ∧ (∃ b ∈ B, G.Adj q b)) : False := by
  have hSa : ∀ a ∈ A, a ∈ A ∪ B ∪ C := fun a h => Or.inl (Or.inl h)
  have hSb : ∀ b ∈ B, b ∈ A ∪ B ∪ C := fun b h => Or.inl (Or.inr h)
  obtain ⟨a', ha'⟩ := hS.1.2.2.2.1
  obtain ⟨b', hb'⟩ := hS.1.2.2.2.2.1
  have hva0' : v ≠ a0 := fun h => hl0.2.2 b' (Or.inl hb') (h ▸ hvB b' hb')
  have hvb0' : v ≠ b0 := fun h => hrs0.2.2 a' (Or.inl ha') (h ▸ hvA a' ha')
  have hvZ : ∀ s ∈ A ∪ B, G.Adj v s := by
    rintro s (hs | hs)
    · exact hvA s hs
    · exact hvB s hs
  obtain ⟨q', hq', x', hx', hq'x'⟩ := hQAB
  have hex : ∃ M : List V, Main.IsInducedPath Gᶜ M ∧ M.head? = some v ∧
      (∀ x ∈ M, x = v ∨ x ∈ Q) ∧ ∃ y, M.getLast? = some y ∧ ∃ s ∈ A ∪ B, ¬ G.Adj y s := by
    obtain ⟨P, hP, hPh, hPl, hPQ⟩ := path_in hQc (Set.mem_insert v Q) (Set.mem_insert_of_mem v hq')
    exact ⟨P, hP, hPh, fun x hx => hPQ x hx, q', hPl, x', hx', hq'x'⟩
  obtain ⟨qs, qk, hM, hqsQ, hqk, ⟨z, hz, hqkz⟩, hcomp⟩ := min_antipath2 hvZ hex
  have hqkm : qk ∈ qs := List.mem_of_getLast? hqk
  have hqkQ := hqsQ qk hqkm
  have hqs0 : qs ≠ [] := List.ne_nil_of_mem hqkm
  have hq1 : 1 ≤ qs.length := List.length_pos_of_mem hqkm
  have hqsS : ∀ x ∈ qs, x ∉ A ∪ B ∪ C := fun x hx => hQS x (hqsQ x hx)
  have hqsF : ∀ x ∈ qs, x ∉ F := fun x hx => hQF x (hqsQ x hx)
  have ha0q : ∀ x ∈ qs, G.Adj a0 x := fun x hx => ha0Q x (hqsQ x hx)
  have hb0q : ∀ x ∈ qs, G.Adj b0 x := fun x hx => hb0Q x (hqsQ x hx)
  have hlast : (v :: qs).getLast? = some qk := by
    obtain ⟨q0, t, rfl⟩ := List.exists_cons_of_ne_nil hqs0
    rw [List.getLast?_cons_cons]; exact hqk
  have hcompA : ∀ x ∈ qs, x ≠ qk → ∀ a ∈ A, G.Adj x a := fun x hx h a ha =>
    hcomp x (List.mem_cons_of_mem _ hx) h a (Or.inl ha)
  have hcompB : ∀ x ∈ qs, x ≠ qk → ∀ b ∈ B, G.Adj x b := fun x hx h b hb =>
    hcomp x (List.mem_cons_of_mem _ hx) h b (Or.inr hb)
  have notin : ∀ y ∈ A ∪ B ∪ C, y ∉ v :: qs := by
    intro y hy h
    rcases List.mem_cons.1 h with h | h
    · exact hvS (h ▸ hy)
    · exact hqsS y h hy
  have ext : ∀ y ∈ A ∪ B, ¬ G.Adj qk y → Main.IsInducedPath Gᶜ (v :: (qs ++ [y])) := by
    intro y hy hqy
    have hyS : y ∈ A ∪ B ∪ C := Or.inl hy
    refine ip_snoc hM (notin y hyS) (fun x hx => ?_)
    rw [hlast, Option.some_inj, SimpleGraph.compl_adj]
    by_cases hxq : x = qk
    · subst hxq
      exact iff_of_true ⟨fun h => hqsS x hqkm (h ▸ hyS), hqy⟩ rfl
    · exact iff_of_false (fun h => h.2 (hcomp x hx hxq y hy)) (fun h => hxq h.symm)
  have hyq : ∀ y ∈ A ∪ B, G.Adj qk y → ∀ x ∈ qs, G.Adj x y := by
    intro y hy hqy x hx
    by_cases hxq : x = qk
    · rw [hxq]; exact hqy
    · exact hcomp x (List.mem_cons_of_mem _ hx) hxq y hy
  have nin : ∀ y ∈ A ∪ B, ∀ w, y ≠ w → y ∉ v :: (qs ++ [w]) := by
    intro y hy w hyw h
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h
    · exact hvS (h ▸ Or.inl hy)
    · exact hqsS y h (Or.inl hy)
    · exact hyw h
  have ninQ : ∀ c, (∀ x ∈ qs, G.Adj c x) → c ≠ v → ∀ w, c ≠ w → c ∉ v :: (qs ++ [w]) := by
    intro c hc hcv w hcw h
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h
    · exact hcv h
    · exact (hc c h).ne rfl
    · exact hcw h
  have hk : Odd qs.length := by
    rcases hz with hzA | hzB
    · have := even_of_apex hG hq1 (ext z (Or.inl hzA) hqkz)
        (ninQ b0 hb0q hvb0'.symm z (fun h => hrs0.1 (h ▸ hSa z hzA)))
        (fun h => hvb0 h.symm) (hrs0.2.2 z (Or.inl hzA)) hb0q
      obtain ⟨m, hm⟩ := this; exact ⟨m - 1, by omega⟩
    · have := even_of_apex hG hq1 (ext z (Or.inr hzB) hqkz)
        (ninQ a0 ha0q hva0'.symm z (fun h => hl0.1 (h ▸ hSb z hzB)))
        (fun h => hva0 h.symm) (hl0.2.2 z (Or.inl hzB)) ha0q
      obtain ⟨m, hm⟩ := this; exact ⟨m - 1, by omega⟩
  have notEven : ¬ Even (qs.length + 2) := by
    intro h; obtain ⟨m, hm⟩ := h; obtain ⟨m', hm'⟩ := hk; omega
  have six1 : ∀ a ∈ A, G.Adj qk a → ∀ b ∈ B, ¬ G.Adj qk b → G.Adj a b := by
    intro a ha hqa b hb hqb
    by_contra hab
    exact notEven (six_gen hG hq1 (ext b (Or.inr hb) hqb)
      (nin a (Or.inl ha) b (fun h => Set.disjoint_left.1 hS.1.1 ha (h ▸ hb)))
      (hvA a ha) (hyq a (Or.inl ha) hqa) (fun h => hab h.symm)
      (ninQ b0 hb0q hvb0'.symm b (fun h => hrs0.1 (h ▸ hSb b hb)))
      (fun h => hrs0.1 (h ▸ hSa a ha)) (fun h => hvb0 h.symm) (hrs0.2.2 a (Or.inl ha))
      hb0q (hrs0.2.1 b hb))
  have six2 : ∀ a ∈ A, ¬ G.Adj qk a → ∀ b ∈ B, G.Adj qk b → G.Adj a b := by
    intro a ha hqa b hb hqb
    by_contra hab
    exact notEven (six_gen hG hq1 (ext a (Or.inl ha) hqa)
      (nin b (Or.inr hb) a (fun h => Set.disjoint_left.1 hS.1.1 ha (h ▸ hb)))
      (hvB b hb) (hyq b (Or.inr hb) hqb) hab
      (ninQ a0 ha0q hva0'.symm a (fun h => hl0.1 (h ▸ hSa a ha)))
      (fun h => hl0.1 (h ▸ hSb b hb)) (fun h => hva0 h.symm) (hl0.2.2 b (Or.inl hb))
      ha0q (hl0.2.1 a ha))
  obtain ⟨⟨a1', ha1', hqa1'⟩, -⟩ := hQnb qk hqkQ
  have hA2 : ∃ a ∈ A, ¬ G.Adj qk a := by
    rcases hz with hzA | hzB
    · exact ⟨z, hzA, hqkz⟩
    · obtain ⟨a, ha, hza⟩ := SPGT.S13B.B_nonnbr hS z hzB
      refine ⟨a, ha, fun hqa => hza ?_⟩
      exact (six1 a ha hqa z hzB hqkz).symm
  obtain ⟨a2', ha2', hqa2'⟩ := hA2
  obtain ⟨r1, r2, hst, ⟨a1, ⟨ha1A, hqa1⟩, ha1⟩, ⟨a2, ⟨ha2A, hqa2⟩, ha2⟩⟩ :=
    hS.2.2.1 {a | a ∈ A ∧ G.Adj qk a} {a | a ∈ A ∧ ¬ G.Adj qk a} ⟨a1', ha1', hqa1'⟩
      ⟨a2', ha2', hqa2'⟩ (Set.disjoint_left.2 fun x h1 h2 => h2.2 h1.2)
      (by ext x; simp only [Set.mem_union, Set.mem_setOf_eq]; tauto)
  obtain ⟨a1'', e1, ha1'', he1⟩ := rung_ends hst.1
  obtain ⟨a2'', e2, ha2'', he2⟩ := rung_ends hst.2.1
  rw [ha1] at ha1''; cases ha1''
  rw [ha2] at ha2''; cases ha2''
  obtain ⟨-, -, he1B, -⟩ := rung_cls hst.1 ha1 he1
  obtain ⟨-, -, he2B, -⟩ := rung_cls hst.2.1 ha2 he2
  have ha1m : a1 ∈ r1 := List.mem_of_mem_head? ha1
  have he1m : e1 ∈ r1 := List.mem_of_getLast? he1
  have ha2m : a2 ∈ r2 := List.mem_of_mem_head? ha2
  have he2m : e2 ∈ r2 := List.mem_of_getLast? he2
  have dAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h => Set.disjoint_left.1 hS.1.1 hx (h ▸ hy)
  have n11 : ¬ G.Adj a1 e2 := by
    rw [step_adj hS hst ha1 he1 ha2 he2 ha1m he2m]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact dAB a2 ha2A e2 he2B h.symm
    · exact dAB a1 ha1A e1 he1B h
  have n22 : ¬ G.Adj a2 e1 := by
    intro h
    rw [G.adj_comm, step_adj hS hst ha1 he1 ha2 he2 he1m ha2m] at h
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact dAB a1 ha1A e1 he1B h.symm
    · exact dAB a2 ha2A e2 he2B h
  have hqe2 : G.Adj qk e2 := by
    by_contra h; exact n11 (six1 a1 ha1A hqa1 e2 he2B h)
  have hqe1 : ¬ G.Adj qk e1 := by
    intro h; exact n22 (six2 a2 ha2A hqa2 e1 he1B h)
  have h12 : G.Adj a1 e1 := six1 a1 ha1A hqa1 e1 he1B hqe1
  have h21 : G.Adj a2 e2 := six2 a2 ha2A hqa2 e2 he2B hqe2
  exact fin115P hG hS hFconn hFS hFedges hl0 hrs0 hfa hfb ha0f hb0f ha1A ha2A he2B he1B h12 h21
    n11 n22 hvF hvS hva0 hvb0 hvA hvB hk hqk (ext a2 (Or.inl ha2A) hqa2)
    (ext e1 (Or.inr he1B) hqe1) hqsS hqsF ha0q hb0q
    (fun x hx => (hyq a1 (Or.inl ha1A) hqa1 x hx).symm)
    (fun x hx => (hyq e2 (Or.inr he2B) hqe2 x hx).symm)
end l115d
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S13CL
open StrongPerfectGraph
section l115e
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem pathF {F : Set V} (hF : Main.IsConnectedSet G F) {x y fx fy : V} (hfx : fx ∈ F)
    (hfy : fy ∈ F) (hx : G.Adj x fx) (hy : G.Adj y fy) :
    ∃ p : List V, Main.IsInducedPath G p ∧ p.head? = some x ∧ p.getLast? = some y ∧
      ∀ z ∈ p, z = x ∨ z = y ∨ z ∈ F := by
  have h0 : Main.IsConnectedSet G (insert x (insert y F)) :=
    conn_insert (conn_insert hF hfy hy) (Or.inr hfx) hx
  obtain ⟨p, hp, h1, h2, h3⟩ := path_in h0 (Set.mem_insert _ _) (Or.inr (Set.mem_insert _ _))
  exact ⟨p, hp, h1, h2, h3⟩
theorem pathF_star {S F : Set V} (hFconn : Main.IsConnectedSet G F) (hFS : ∀ f ∈ F, f ∉ S)
    (hFedges : ∀ f ∈ F, ∀ s ∈ S, ¬ G.Adj f s)
    {v t a fv ft : V} (hfv : fv ∈ F) (hft : ft ∈ F) (hvf : G.Adj v fv) (htf : G.Adj t ft)
    (hvS : v ∉ S) (htS : t ∉ S) (hva : v ≠ a) (hta : t ≠ a) (haF : a ∉ F) :
    ∃ P : List V, Main.IsInducedPath G P ∧ P.head? = some v ∧ P.getLast? = some t ∧
      (∀ x ∈ P, x ∉ S ∧ x ≠ a) ∧ (∀ x ∈ P, x ≠ v → x ≠ t → ∀ s ∈ S, ¬ G.Adj x s) := by
  obtain ⟨P, hP, h1, h2, h3⟩ := pathF hFconn hfv hft hvf htf
  refine ⟨P, hP, h1, h2, fun x hx => ?_, fun x hx hxv hxt => ?_⟩
  · rcases h3 x hx with h | h | h
    · rw [h]; exact ⟨hvS, hva⟩
    · rw [h]; exact ⟨htS, hta⟩
    · exact ⟨hFS x h, fun e => haF (by rw [← e]; exact h)⟩
  · rcases h3 x hx with h | h | h
    · exact absurd h hxv
    · exact absurd h hxt
    · exact hFedges x h
theorem mk_ban (hS : OddPrism.IsStepConnected G A C B) {F : Set V} (hF : Main.IsConnectedSet G F)
    (hFS : ∀ f ∈ F, f ∉ A ∪ B ∪ C) (hFedges : ∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s)
    {a0 b0 fa fb : V} (hl0 : OddPrism.IsLeftStar G A C B a0)
    (hrs0 : OddPrism.IsRightStar G A C B b0)
    (hfa : fa ∈ F) (hfb : fb ∈ F) (ha0f : G.Adj a0 fa) (hb0f : G.Adj b0 fb) :
    ∃ r0, OddPrism.IsBanister G A C B r0 ∧ r0.head? = some a0 ∧ r0.getLast? = some b0 := by
  obtain ⟨r0, hip, h1, h2, h3⟩ := pathF hF hfa hfb ha0f hb0f
  refine ⟨r0, ⟨hip, fun x hx => ?_, a0, b0, h1, h2, hl0, hrs0, fun x hx hxa hxb => ?_⟩, h1, h2⟩
  · rcases h3 x hx with h | h | h
    · rw [h]; exact hl0.1
    · rw [h]; exact hrs0.1
    · exact hFS x h
  · rcases h3 x hx with h | h | h
    · exact absurd h hxa
    · exact absurd h hxb
    · exact hFedges x h
theorem nbrB (hG : OddPrism.IsBerge G) (hK4 : ¬ OddPrism.AppearsIn OddPrism.K4 G)
    (hS : OddPrism.IsStepConnected G A C B) {F : Set V} (hFconn : Main.IsConnectedSet G F)
    (hFS : ∀ f ∈ F, f ∉ A ∪ B ∪ C) (hFedges : ∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s)
    {a0 b0 fa fb : V} (hl0 : OddPrism.IsLeftStar G A C B a0)
    (hrs0 : OddPrism.IsRightStar G A C B b0)
    (hfa : fa ∈ F) (hfb : fb ∈ F) (ha0f : G.Adj a0 fa) (hb0f : G.Adj b0 fb)
    {x fx : V} (hfx : fx ∈ F) (hxf : G.Adj x fx) (hxF : x ∉ F)
    (hxS : ∃ s ∈ A ∪ B ∪ C, G.Adj x s) (hxa0 : x ≠ a0)
    (hxl : ¬ OddPrism.IsLeftStar G A C B x) :
    ∃ b ∈ B, G.Adj x b := by
  by_contra hno
  push_neg at hno
  apply hxl
  obtain ⟨b', hb'⟩ := hS.1.2.2.2.2.1
  obtain ⟨a', ha'⟩ := hS.1.2.2.2.1
  have hxb0 : x ≠ b0 := fun h => hno b' hb' (by rw [h]; exact hrs0.2.1 b' hb')
  have hxS' : x ∉ A ∪ B ∪ C := fun h => hFedges fx hfx x h hxf.symm
  have ha0F : a0 ∉ F := fun h => hFedges a0 h a' (Or.inl (Or.inl ha')) (hl0.2.1 a' ha')
  obtain ⟨r0, hr0, h1, h2⟩ := mk_ban hS hFconn hFS hFedges hl0 hrs0 hfa hfb ha0f hb0f
  obtain ⟨P, hP, hPv, hPb, hPout, hPint⟩ := pathF_star hFconn hFS hFedges hfx hfb hxf hb0f hxS'
    hrs0.1 hxa0 (ban_ne hS hl0 hrs0).symm ha0F
  refine SPGT.S13.lemma_11_1 G hG hK4 A C B hS r0 hr0 a0 b0 h1 h2 x hxS' ?_ hno P hP hPv hPb
    hPout hPint
  obtain ⟨s, hs, hxs⟩ := hxS
  rcases hs with (hs | hs) | hs
  · exact ⟨s, Or.inl hs, hxs⟩
  · exact absurd hxs (hno s hs)
  · exact ⟨s, Or.inr hs, hxs⟩
theorem exitQ {H : SimpleGraph V} {X Q : Set V} {a b : V} (h : RW H X a b) (ha : a ∉ Q)
    (hb : b ∈ Q) : ∃ u ∈ X, u ∉ Q ∧ ∃ q ∈ Q, H.Adj u q := by
  revert hb
  induction h with
  | refl => intro hb; exact absurd hb ha
  | @tail c d hac hcd ih =>
    intro hb
    by_cases hc : c ∈ Q
    · exact ih hc
    · exact ⟨c, hcd.2.1, hc, d, hb, hcd.1⟩
theorem touch {H : SimpleGraph V} {X : Set V} {r : V} :
    ∀ a, RW H X a r → a ≠ r → ∃ p ∈ compOf H (X \ {r}) a, H.Adj p r := by
  intro a h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro h; exact absurd rfl h
  | @head a c hac hcr ih =>
    intro har
    by_cases hc : c = r
    · rw [hc] at hac
      exact ⟨a, self_mem_compOf ⟨hac.2.1, har⟩, hac.1⟩
    · obtain ⟨p, hp, hpr⟩ := ih hc
      have hcm : c ∈ compOf H (X \ {r}) a :=
        compOf_adj (self_mem_compOf ⟨hac.2.1, har⟩) ⟨hac.2.2, hc⟩ hac.1
      exact ⟨p, compOf_RW hcm hp.2, hpr⟩
theorem c2 (hG : OddPrism.IsBerge G) (hK4 : ¬ OddPrism.AppearsIn OddPrism.K4 G)
    (hprism : ¬ OddPrism.ContainsEvenPrism G) {F Q : Set V}
    (hB : OddPrism.IsOneBreaker G A C B F Q) :
    (∀ r, OddPrism.IsRightStar G A C B r → (∃ f ∈ F, G.Adj r f) → ∀ q ∈ Q, G.Adj r q) ∧
    (∀ q ∈ Q, ¬ OddPrism.IsRightStar G A C B q) := by
  obtain ⟨hS, ⟨hFS, hFconn, hFedges, -, -⟩, ⟨hQS, hQc⟩, ⟨-, hBQ⟩, hQnb, ⟨u, hu, huf, huQ⟩,
    hQnl⟩ := hB
  have key : ∀ Q' : Set V, Q' ⊆ Q → Main.IsConnectedSet Gᶜ Q' →
      (∃ b ∈ B, ∃ q ∈ Q', ¬ G.Adj b q) →
      ∀ r, OddPrism.IsRightStar G A C B r → (∃ f ∈ F, G.Adj r f) → ∀ q ∈ Q', G.Adj r q := by
    intro Q' hQ' hc hb r hr hrf
    by_contra hcon
    push_neg at hcon
    exact OddPrism.no_anticonnected_breaking_set G hG hK4 hprism A C B hS F hFS hFconn hFedges
      ⟨Q', fun q hq => hQS (hQ' hq), hc, ⟨r, hr, hrf, hcon⟩, hb,
        ⟨u, hu, huf, fun q hq => huQ q (hQ' hq)⟩, fun q hq => (hQnb q (hQ' hq)).1,
        fun q hq => (hQnb q (hQ' hq)).2, fun q hq => hQnl q (hQ' hq)⟩
  refine ⟨key Q le_rfl hQc hBQ, ?_⟩
  intro q hq hqr
  obtain ⟨b, hb, q', hq', hbq'⟩ := hBQ
  have hqq' : q' ≠ q := by
    intro h; rw [h] at hbq'; exact hbq' (hqr.2.1 b hb).symm
  obtain ⟨p, hp, hpq⟩ := touch q' ((conn_iff_RW.mp hQc) q' hq' q hq) hqq'
  have hsub : compOf Gᶜ (Q \ {q}) q' ⊆ Q := fun x hx => (compOf_sub _ _ _ hx).1
  have := key _ hsub (compOf_conn _ _ _) ⟨b, hb, q', self_mem_compOf ⟨hq', hqq'⟩, hbq'⟩ q hqr
    (hQnb q hq).1 p hp
  exact ((SimpleGraph.compl_adj _ _ _).mp hpq).2 this.symm
theorem breaker_rev {F Q : Set V} (hB : OddPrism.IsOneBreaker G A C B F Q)
    (hRc : ∀ r, OddPrism.IsRightStar G A C B r → (∃ f ∈ F, G.Adj r f) → ∀ q ∈ Q, G.Adj r q)
    (hRQ : ∀ q ∈ Q, ¬ OddPrism.IsRightStar G A C B q) :
    OddPrism.IsOneBreaker G B C A F Q := by
  obtain ⟨hS, ⟨hFS, hFconn, hFedges, hlF, hrF⟩, ⟨hQS, hQc⟩, ⟨hAQ, hBQ⟩, hQnb, hlQ, hQnl⟩ := hB
  obtain ⟨r, hr, hrf⟩ := hrF
  obtain ⟨u, hu, huf⟩ := hlF
  unfold OddPrism.IsOneBreaker
  rw [SPGT.S13B.uBA A C B]
  exact ⟨SPGT.S13B.sc_reverse hS, ⟨hFS, hFconn, hFedges, ⟨r, SPGT.S13B.leftStar_rev.mpr hr, hrf⟩,
    ⟨u, SPGT.S13B.rightStar_rev.mpr hu, huf⟩⟩, ⟨hQS, hQc⟩, ⟨hBQ, hAQ⟩, hQnb,
    ⟨r, SPGT.S13B.leftStar_rev.mpr hr, hrf, hRc r hr hrf⟩,
    fun q hq h => hRQ q hq (SPGT.S13B.leftStar_rev.mp h)⟩
theorem c1 {F Q : Set V} (hB : OddPrism.IsOneBreaker G A C B F Q)
    (hmax : ∀ F' Q', (OddPrism.IsOneBreaker G A C B F' Q' ∨ OddPrism.IsOneBreaker G B C A F' Q') →
      F'.ncard + Q'.ncard ≤ F.ncard + Q.ncard)
    {x f : V} (hxF : x ∉ F) (hf : f ∈ F) (hxf : G.Adj x f) : ∃ s ∈ A ∪ B ∪ C, G.Adj x s := by
  by_contra hno
  push_neg at hno
  obtain ⟨hS, ⟨hFS, hFconn, hFedges, ⟨u, hu, fu, hfu, hufu⟩, ⟨w, hw, fw, hfw, hwfw⟩⟩,
    ⟨hQS, hQc⟩, hAB, hQnb, ⟨u', hu', ⟨fu', hfu', hufu'⟩, hu'Q⟩, hQnl⟩ := hB
  have hxS : x ∉ A ∪ B ∪ C := fun h => hFedges f hf x h hxf.symm
  have hB' : OddPrism.IsOneBreaker G A C B (insert x F) Q := by
    refine ⟨hS, ⟨?_, conn_insert hFconn hf hxf, ?_, ⟨u, hu, fu, Or.inr hfu, hufu⟩,
      ⟨w, hw, fw, Or.inr hfw, hwfw⟩⟩, ⟨?_, hQc⟩, hAB, ?_,
      ⟨u', hu', ⟨fu', Or.inr hfu', hufu'⟩, hu'Q⟩, hQnl⟩
    · intro y hy
      rcases hy with hyx | hy
      · rw [hyx]; exact hxS
      · exact hFS hy
    · intro y hy s hs
      rcases hy with hyx | hy
      · rw [hyx]; exact hno s hs
      · exact hFedges y hy s hs
    · intro q hq hm
      rcases hm with hqS | hqx | hqF
      · exact hQS hq (Or.inl hqS)
      · rw [hqx] at hq
        obtain ⟨s, hs, hqs⟩ := (hQnb x hq).2
        exact hno s hs hqs
      · exact hQS hq (Or.inr hqF)
    · intro q hq
      obtain ⟨⟨g, hg, hqg⟩, hs⟩ := hQnb q hq
      exact ⟨⟨g, Or.inr hg, hqg⟩, hs⟩
  have := hmax _ _ (Or.inl hB')
  rw [Set.ncard_insert_of_notMem hxF (Set.toFinite F)] at this
  omega
theorem extQ {F Q : Set V} (hB : OddPrism.IsOneBreaker G A C B F Q)
    (hlQall : ∀ u, OddPrism.IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) → ∀ q ∈ Q, G.Adj u q)
    {v fv q1 : V} (hvF : v ∉ F) (hfv : fv ∈ F) (hvf : G.Adj v fv)
    (hvS' : ∃ s ∈ A ∪ B ∪ C, G.Adj v s) (hq1 : q1 ∈ Q) (hvq1 : Gᶜ.Adj v q1)
    {u : V} (hu : OddPrism.IsLeftStar G A C B u) (huf : ∃ f ∈ F, G.Adj u f) (huv : G.Adj u v) :
    OddPrism.IsOneBreaker G A C B F (insert v Q) := by
  obtain ⟨hS, hFp, ⟨hQS, hQc⟩, ⟨⟨a, ha, q, hq, haq⟩, ⟨b, hb, q', hq', hbq'⟩⟩, hQnb, -, hQnl⟩ := hB
  have hvS : v ∉ A ∪ B ∪ C := fun h => hFp.2.2.1 fv hfv v h hvf.symm
  refine ⟨hS, hFp, ⟨?_, conn_insert hQc hq1 hvq1⟩,
    ⟨⟨a, ha, q, Or.inr hq, haq⟩, ⟨b, hb, q', Or.inr hq', hbq'⟩⟩, ?_, ⟨u, hu, huf, ?_⟩, ?_⟩
  · intro y hy hm
    rcases hy with hy | hy
    · rw [hy] at hm
      rcases hm with h | h
      · exact hvS h
      · exact hvF h
    · exact hQS hy hm
  · intro y hy
    rcases hy with hy | hy
    · rw [hy]; exact ⟨⟨fv, hfv, hvf⟩, hvS'⟩
    · exact hQnb y hy
  · intro y hy
    rcases hy with hy | hy
    · rw [hy]; exact huv
    · exact hlQall u hu huf y hy
  · intro y hy
    rcases hy with hy | hy
    · rw [hy]; intro hl
      exact ((SimpleGraph.compl_adj _ _ _).mp hvq1).2 (hlQall v hl ⟨fv, hfv, hvf⟩ q1 hq1)
    · exact hQnl y hy
theorem c3 (hG : Main.IsBerge G) (hS : OddPrism.IsStepConnected G A C B) {F N N1 : Set V}
    (hFS1 : ∀ f ∈ F, f ∉ A ∪ B ∪ C) (hFedges : ∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s)
    (hN : ∀ x, x ∈ N ↔ x ∉ F ∧ ∃ f ∈ F, G.Adj x f) (hN1N : ∀ x ∈ N1, x ∈ N)
    (hN1c : ∀ x ∈ N, x ∉ N1 → ∀ y ∈ N1, G.Adj x y)
    {a0 fa : V} (hl0 : OddPrism.IsLeftStar G A C B a0) (hfa : fa ∈ F) (ha0f : G.Adj a0 fa)
    (ha0N1 : a0 ∉ N1) {q0 : V} (hq0 : q0 ∈ N1) (hN1B : ∀ x ∈ N1, ∃ b ∈ B, G.Adj x b) :
    Main.AdmitsBalancedSkewPartition G := by
  obtain ⟨a', ha'⟩ := hS.1.2.2.2.1
  have hBCS : ∀ x ∈ B ∪ C, x ∈ A ∪ B ∪ C := by
    intro x hx
    rcases hx with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have ha0F : a0 ∉ F := fun h => hFedges a0 h a' (Or.inl (Or.inl ha')) (hl0.2.1 a' ha')
  have ha0N : a0 ∈ N := (hN a0).mpr ⟨ha0F, fa, hfa, ha0f⟩
  have hNS : ∀ x ∈ N, x ∉ A ∪ B ∪ C := by
    intro x hx hxS
    obtain ⟨-, f, hf, hxf⟩ := (hN x).mp hx
    exact hFedges f hf x hxS hxf.symm
  have hdBN : Disjoint (B ∪ C) N1 :=
    Set.disjoint_left.mpr fun x hx h1 => hNS x (hN1N x h1) (hBCS x hx)
  have hdBF : Disjoint (B ∪ C) F :=
    Set.disjoint_left.mpr fun x hx h1 => hFS1 x h1 (hBCS x hx)
  have hdNF : Disjoint N1 F :=
    Set.disjoint_left.mpr fun x h1 hf => ((hN x).mp (hN1N x h1)).1 hf
  have hbal1 : Main.IsBalanced G (B ∪ C) N1 :=
    SPGT.Tools.lemma_2_6 G hG (B ∪ C) N1 hdBN a0 (fun h => hl0.1 (hBCS a0 h)) ha0N1
      (fun y hy => hN1c a0 ha0N ha0N1 y hy) (fun y hy => hl0.2.2 y hy)
  have hbal : Main.IsBalanced G F N1 :=
    SPGT.Tools.lemma_2_7_1 G hG (B ∪ C) N1 F hdBN hdBF hdNF hbal1 (SPGT.S13B.BC_conn hS)
      (fun x hx => by obtain ⟨b, hb, hxb⟩ := hN1B x hx; exact ⟨b, Or.inl hb, hxb⟩)
      (fun a ha f hf h => hFedges f hf a (hBCS a ha) h.symm)
  refine SPGT.Tools.lemma_4_5 G hG (N \ N1) N1 F (F ∪ N)ᶜ ⟨a0, ha0N, ha0N1⟩ ⟨q0, hq0⟩
    ⟨fa, hfa⟩ ⟨a', ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr (Or.inr hbal))
  · intro h
    rcases h with h | h
    · exact hFS1 a' h (Or.inl (Or.inl ha'))
    · exact hNS a' h (Or.inl (Or.inl ha'))
  · apply Set.eq_univ_of_forall
    intro x
    by_cases h1 : x ∈ F
    · exact Or.inl (Or.inr h1)
    by_cases h2 : x ∈ N
    · by_cases h3 : x ∈ N1
      · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inl (Or.inl (Or.inl ⟨h2, h3⟩))
    · exact Or.inr (fun h => h.elim h1 h2)
  · exact Set.disjoint_left.mpr fun x hx hy => hx.2 hy
  · exact Set.disjoint_left.mpr fun x hx hf => ((hN x).mp hx.1).1 hf
  · exact Set.disjoint_left.mpr fun x hx hr => hr (Or.inr hx.1)
  · exact hdNF
  · exact Set.disjoint_left.mpr fun x hy hr => hr (Or.inr (hN1N x hy))
  · exact Set.disjoint_left.mpr fun x hf hr => hr (Or.inl hf)
  · intro l hl r hr hlr
    exact hr (Or.inr ((hN r).mpr ⟨fun h => hr (Or.inl h), l, hl, hlr.symm⟩))
  · intro x hx y hy
    exact hN1c x hx.1 hx.2 y hy
end l115e
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S13CL
open StrongPerfectGraph
section l115
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem core115 (hG : OddPrism.IsBerge G) (hK4 : ¬ OddPrism.AppearsIn OddPrism.K4 G)
    (hprism : ¬ OddPrism.ContainsEvenPrism G) {F Q : Set V}
    (hB : OddPrism.IsOneBreaker G A C B F Q)
    (hnot : ¬ Main.AdmitsBalancedSkewPartition G)
    (hmax : ∀ F' Q', (OddPrism.IsOneBreaker G A C B F' Q' ∨ OddPrism.IsOneBreaker G B C A F' Q') →
      F'.ncard + Q'.ncard ≤ F.ncard + Q.ncard) : False := by
  have hG' : Main.IsBerge G := hG
  obtain ⟨hS, ⟨hFS, hFconn, hFedges, ⟨a0, hl0, fa, hfa, ha0f⟩, ⟨b0, hrs0, fb, hfb, hb0f⟩⟩,
    ⟨hQS, hQc⟩, ⟨⟨a', ha'A, q0, hq0, ha'q0⟩, -⟩, hQnb, -, hQnl⟩ := id hB
  have hFS1 : ∀ f ∈ F, f ∉ A ∪ B ∪ C := fun f hf => hFS hf
  have hQS1 : ∀ q ∈ Q, q ∉ A ∪ B ∪ C := fun q hq h => hQS hq (Or.inl h)
  have hQF1 : ∀ q ∈ Q, q ∉ F := fun q hq h => hQS hq (Or.inr h)
  have hNS : ∀ x f, f ∈ F → G.Adj x f → x ∉ A ∪ B ∪ C :=
    fun x f hf hxf hx => hFedges f hf x hx hxf.symm
  obtain ⟨b', hb'⟩ := hS.1.2.2.2.2.1
  have ha0F : a0 ∉ F := fun h => hFedges a0 h a' (Or.inl (Or.inl ha'A)) (hl0.2.1 a' ha'A)
  have hb0F : b0 ∉ F := fun h => hFedges b0 h b' (Or.inl (Or.inr hb')) (hrs0.2.1 b' hb')
  have hab : a0 ≠ b0 := ban_ne hS hl0 hrs0
  obtain ⟨hRc, hRQ⟩ := c2 hG hK4 hprism hB
  have hBr := breaker_rev hB hRc hRQ
  obtain ⟨hLc', -⟩ := c2 hG hK4 hprism hBr
  have hLc : ∀ u, OddPrism.IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) → ∀ q ∈ Q, G.Adj u q :=
    fun u hu hf => hLc' u (SPGT.S13B.rightStar_rev.mpr hu) hf
  have hc1 : ∀ x f, x ∉ F → f ∈ F → G.Adj x f → ∃ s ∈ A ∪ B ∪ C, G.Adj x s :=
    fun x f hxF hf hxf => c1 hB hmax hxF hf hxf
  have hS' := SPGT.S13B.sc_reverse hS
  have hFS' : ∀ f ∈ F, f ∉ B ∪ A ∪ C := by rw [SPGT.S13B.uBA]; exact hFS1
  have hFedges' : ∀ f ∈ F, ∀ s ∈ B ∪ A ∪ C, ¬ G.Adj f s := by rw [SPGT.S13B.uBA]; exact hFedges
  have hl0' : OddPrism.IsLeftStar G B C A b0 := SPGT.S13B.leftStar_rev.mpr hrs0
  have hrs0' : OddPrism.IsRightStar G B C A a0 := SPGT.S13B.rightStar_rev.mpr hl0
  have hnbB : ∀ x fx, fx ∈ F → G.Adj x fx → x ∉ F → x ≠ a0 →
      ¬ OddPrism.IsLeftStar G A C B x → ∃ b ∈ B, G.Adj x b :=
    fun x fx hfx hxf hxF hxa hxl => nbrB hG hK4 hS hFconn hFS1 hFedges hl0 hrs0 hfa hfb ha0f hb0f
      hfx hxf hxF (hc1 x fx hxF hfx hxf) hxa hxl
  have hnbA : ∀ x fx, fx ∈ F → G.Adj x fx → x ∉ F → x ≠ b0 →
      ¬ OddPrism.IsRightStar G A C B x → ∃ a ∈ A, G.Adj x a := by
    intro x fx hfx hxf hxF hxb hxr
    refine nbrB hG hK4 hS' hFconn hFS' hFedges' hl0' hrs0' hfb hfa hb0f ha0f hfx hxf hxF ?_ hxb
      (fun h => hxr (SPGT.S13B.leftStar_rev.mp h))
    rw [SPGT.S13B.uBA]; exact hc1 x fx hxF hfx hxf
  obtain ⟨N, hN⟩ : ∃ N : Set V, ∀ x, x ∈ N ↔ x ∉ F ∧ ∃ f ∈ F, G.Adj x f :=
    ⟨{x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}, fun x => Iff.rfl⟩
  have hQN : Q ⊆ N := fun q hq => (hN q).mpr ⟨hQF1 q hq, (hQnb q hq).1⟩
  have hq0N := hQN hq0
  have hN1N : ∀ x ∈ compOf Gᶜ N q0, x ∈ N := fun x hx => compOf_sub _ _ _ hx
  have hN1c : ∀ x ∈ N, x ∉ compOf Gᶜ N q0 → ∀ y ∈ compOf Gᶜ N q0, G.Adj x y := by
    intro x hx hx1 y hy
    by_contra hxy
    exact hx1 (compOf_adj hy hx ((SimpleGraph.compl_adj _ _ _).mpr
      ⟨fun h => hx1 (h ▸ hy), fun h => hxy h.symm⟩))
  have hstar : ∃ x ∈ compOf Gᶜ N q0,
      OddPrism.IsLeftStar G A C B x ∨ OddPrism.IsRightStar G A C B x := by
    by_contra hno
    push_neg at hno
    apply hnot
    have ha0N1 : a0 ∉ compOf Gᶜ N q0 := fun h => (hno a0 h).1 hl0
    refine c3 hG' hS hFS1 hFedges hN hN1N hN1c hl0 hfa ha0f ha0N1 (self_mem_compOf hq0N) ?_
    intro x hx
    obtain ⟨hxF, fx, hfx, hxf⟩ := (hN x).mp (hN1N x hx)
    exact hnbB x fx hfx hxf hxF (fun h => ha0N1 (h ▸ hx)) (hno x hx).1
  obtain ⟨x, hx, hxs⟩ := hstar
  have hxQ : x ∉ Q := by
    intro hxQ
    rcases hxs with h | h
    · exact hQnl x hxQ h
    · exact hRQ x hxQ h
  obtain ⟨v, hvN1, hvQ, q1, hq1, hvq1⟩ :=
    exitQ ((conn_iff_RW.mp (compOf_conn Gᶜ N q0)) x hx q0 (self_mem_compOf hq0N)) hxQ hq0
  have hvN := hN1N v hvN1
  obtain ⟨hvF, fv, hfv, hvf⟩ := (hN v).mp hvN
  have hvS : v ∉ A ∪ B ∪ C := hNS v fv hfv hvf
  have hvS' := hc1 v fv hvF hfv hvf
  have hvq1' := (SimpleGraph.compl_adj _ _ _).mp hvq1
  have hvl : ¬ OddPrism.IsLeftStar G A C B v :=
    fun h => hvq1'.2 (hLc v h ⟨fv, hfv, hvf⟩ q1 hq1)
  have hvr : ¬ OddPrism.IsRightStar G A C B v :=
    fun h => hvq1'.2 (hRc v h ⟨fv, hfv, hvf⟩ q1 hq1)
  have hva0 : v ≠ a0 := fun h => hvl (by rw [h]; exact hl0)
  have hvb0 : v ≠ b0 := fun h => hvr (by rw [h]; exact hrs0)
  have hcardQ : (insert v Q).ncard = Q.ncard + 1 :=
    Set.ncard_insert_of_notMem hvQ (Set.toFinite Q)
  have noL : ¬ G.Adj a0 v := by
    intro h
    have := hmax F (insert v Q)
      (Or.inl (extQ hB hLc hvF hfv hvf hvS' hq1 hvq1 hl0 ⟨fa, hfa, ha0f⟩ h))
    omega
  have noR : ¬ G.Adj b0 v := by
    intro h
    have hvS'' : ∃ s ∈ B ∪ A ∪ C, G.Adj v s := by rw [SPGT.S13B.uBA]; exact hvS'
    have := hmax F (insert v Q)
      (Or.inr (extQ hBr (fun u hu hf => hRc u (SPGT.S13B.leftStar_rev.mp hu) hf) hvF hfv hvf
        hvS'' hq1 hvq1 hl0' ⟨fb, hfb, hb0f⟩ h))
    omega
  obtain ⟨r0, hr0, hr0a, hr0b⟩ := mk_ban hS hFconn hFS1 hFedges hl0 hrs0 hfa hfb ha0f hb0f
  obtain ⟨P1, hP1, hP1v, hP1b, hP1out, hP1int⟩ :=
    pathF_star hFconn hFS1 hFedges hfv hfb hvf hb0f hvS hrs0.1 hva0 hab.symm ha0F
  obtain ⟨P2, hP2, hP2v, hP2a, hP2out, hP2int⟩ :=
    pathF_star hFconn hFS1 hFedges hfv hfa hvf ha0f hvS hl0.1 hvb0 hab hb0F
  have hvB : ∀ b ∈ B, G.Adj v b := by
    rcases SPGT.S13.lemma_11_2 G hG hK4 A C B hS r0 hr0 a0 b0 hr0a hr0b v hvS hvS'
      (fun h => noR h.symm) P1 hP1 hP1v hP1b hP1out hP1int P2 hP2 hP2v hP2a hP2out hP2int
      with h | h
    · exact h
    · exact absurd h hvl
  have hvSr : v ∉ B ∪ A ∪ C := by rw [SPGT.S13B.uBA]; exact hvS
  have hvS'' : ∃ s ∈ B ∪ A ∪ C, G.Adj v s := by rw [SPGT.S13B.uBA]; exact hvS'
  obtain ⟨P3, hP3, hP3v, hP3a, hP3out, hP3int⟩ :=
    pathF_star hFconn hFS' hFedges' hfv hfa hvf ha0f hvSr hrs0'.1 hvb0 hab hb0F
  obtain ⟨P4, hP4, hP4v, hP4b, hP4out, hP4int⟩ :=
    pathF_star hFconn hFS' hFedges' hfv hfb hvf hb0f hvSr hl0'.1 hva0 hab.symm ha0F
  have hvA : ∀ a ∈ A, G.Adj v a := by
    rcases SPGT.S13.lemma_11_2 G hG hK4 B C A hS' r0.reverse (SPGT.S13B.banister_reverse hr0)
      b0 a0 (by rw [List.head?_reverse]; exact hr0b) (by rw [List.getLast?_reverse]; exact hr0a)
      v hvSr hvS'' (fun h => noL h.symm) P3 hP3 hP3v hP3a hP3out hP3int
      P4 hP4 hP4v hP4b hP4out hP4int with h | h
    · exact h
    · exact absurd (SPGT.S13B.leftStar_rev.mp h) hvr
  have hQnb' : ∀ q ∈ Q, (∃ a ∈ A, G.Adj q a) ∧ (∃ b ∈ B, G.Adj q b) := by
    intro q hq
    obtain ⟨fq, hfq, hqf⟩ := (hQnb q hq).1
    have hqa0 : q ≠ a0 := fun h => (hLc a0 hl0 ⟨fa, hfa, ha0f⟩ q hq).ne h.symm
    have hqb0 : q ≠ b0 := fun h => (hRc b0 hrs0 ⟨fb, hfb, hb0f⟩ q hq).ne h.symm
    exact ⟨hnbA q fq hfq hqf (hQF1 q hq) hqb0 (hRQ q hq),
      hnbB q fq hfq hqf (hQF1 q hq) hqa0 (hQnl q hq)⟩
  exact final115 hG' hS hFconn hFS1 hFedges hl0 hrs0 hfa hfb ha0f hb0f hvF hvS
    (fun h => noL h.symm) (fun h => noR h.symm) hvA hvB hQS1 hQF1
    (hLc a0 hl0 ⟨fa, hfa, ha0f⟩) (hRc b0 hrs0 ⟨fb, hfb, hb0f⟩)
    (conn_insert hQc hq1 hvq1) ⟨q0, hq0, a', Or.inl ha'A, fun h => ha'q0 h.symm⟩ hQnb'
end l115
theorem main115 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : OddPrism.IsBerge G) (hK4 : ¬ OddPrism.AppearsIn OddPrism.K4 G)
    (hprism : ¬ OddPrism.ContainsEvenPrism G) (h1 : OddPrism.HasOneBreaker G) :
    Main.AdmitsBalancedSkewPartition G := by
  by_contra hnot
  obtain ⟨A, C, B, F, Q, hB⟩ := h1
  obtain ⟨p, hp, hpmax⟩ := Set.exists_max_image
    {p : Set V × Set V | OddPrism.IsOneBreaker G A C B p.1 p.2 ∨
      OddPrism.IsOneBreaker G B C A p.1 p.2}
    (fun p => p.1.ncard + p.2.ncard) (Set.toFinite _) ⟨(F, Q), Or.inl hB⟩
  rcases hp with hp | hp
  · exact core115 hG hK4 hprism hp hnot (fun F' Q' h => hpmax (F', Q') h)
  · exact core115 hG hK4 hprism hp hnot (fun F' Q' h => hpmax (F', Q') h.symm)
end SPGT.S13CL
open StrongPerfectGraph.OddPrism in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : HasOneBreaker G) :
    StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G :=
  SPGT.S13CL.main115 G hG hK4 hprism h1
