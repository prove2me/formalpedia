-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_os_K4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:40:29.59061+00:00
-- url     : https://prove2.me/submissions/25ba8e43-db98-4725-9096-e955e4ff37da

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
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
theorem S61e_ip_single {V : Type*} (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem S61e_ip_pair {V : Type*} (G : SimpleGraph V) (x y : V) (h : G.Adj x y) :
    IsInducedPath G [x, y] := by
  refine ⟨by simp, by simp [h.ne], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, h.symm]
def S61eP {V : Type*} (L : List V) (e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V) : Fin 4 → Fin 4 → List V :=
  ![![[], L, [e₁, f₂], [d₂]], ![L.reverse, [], [d₁], [e₂, f₁]], ![[f₂, e₁], [d₁], [], [e₃]],
    ![[d₂], [f₁, e₂], [e₃], []]]
theorem S61e_cls {V : Type*} (L : List V) (e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V) (u v : Fin 4) (y : V)
    (hy : y ∈ S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u v) :
    (y ∈ L ∧ s(u, v) = s(0, 1)) ∨ (y = e₁ ∧ s(u, v) = s(0, 2)) ∨ (y = f₂ ∧ s(u, v) = s(0, 2)) ∨
    (y = d₂ ∧ s(u, v) = s(0, 3)) ∨ (y = d₁ ∧ s(u, v) = s(1, 2)) ∨ (y = e₂ ∧ s(u, v) = s(1, 3)) ∨
    (y = f₁ ∧ s(u, v) = s(1, 3)) ∨ (y = e₃ ∧ s(u, v) = s(2, 3)) := by
  fin_cases u <;> fin_cases v <;> simp [S61eP] at hy ⊢ <;> tauto
structure S61eCfg {V : Type*} (G : SimpleGraph V) (L : List V) (a z e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V) : Prop where
  ne1L : e₁ ∉ L
  nd2L : d₂ ∉ L
  ne2L : e₂ ∉ L
  nd1L : d₁ ∉ L
  nf1L : f₁ ∉ L
  nf2L : f₂ ∉ L
  ne3L : e₃ ∉ L
  hL0 : L.head? = some a
  hLz : L.reverse.head? = some z
  qe1 : ∀ y ∈ L, (Gᶜ.Adj y e₁ ↔ y = a)
  qd2 : ∀ y ∈ L, (Gᶜ.Adj y d₂ ↔ y = a)
  qe2 : ∀ y ∈ L, (Gᶜ.Adj y e₂ ↔ y = z)
  qd1 : ∀ y ∈ L, (Gᶜ.Adj y d₁ ↔ y = z)
  qf1 : ∀ y ∈ L, ¬ Gᶜ.Adj y f₁
  qf2 : ∀ y ∈ L, ¬ Gᶜ.Adj y f₂
  qe3 : ∀ y ∈ L, ¬ Gᶜ.Adj y e₃
  D : e₁ ≠ d₂ ∧ e₁ ≠ e₂ ∧ e₁ ≠ d₁ ∧ e₁ ≠ f₁ ∧ e₁ ≠ f₂ ∧ e₁ ≠ e₃ ∧ d₂ ≠ e₂ ∧ d₂ ≠ d₁ ∧
      d₂ ≠ f₁ ∧ d₂ ≠ f₂ ∧ d₂ ≠ e₃ ∧ e₂ ≠ d₁ ∧ e₂ ≠ f₁ ∧ e₂ ≠ f₂ ∧ e₂ ≠ e₃ ∧ d₁ ≠ f₁ ∧
      d₁ ≠ f₂ ∧ d₁ ≠ e₃ ∧ f₁ ≠ f₂ ∧ f₁ ≠ e₃ ∧ f₂ ≠ e₃
  hadj : G.Adj e₁ d₁ ∧ G.Adj e₁ e₂ ∧ G.Adj e₁ f₁ ∧ G.Adj e₁ e₃ ∧ G.Adj f₂ d₂ ∧ G.Adj f₂ e₂ ∧
      G.Adj f₂ f₁ ∧ G.Adj d₂ d₁ ∧ G.Adj d₂ e₂ ∧ G.Adj d₁ f₁ ∧ G.Adj e₂ e₃
  c : Gᶜ.Adj e₁ d₂ ∧ Gᶜ.Adj e₁ f₂ ∧ Gᶜ.Adj d₂ f₁ ∧ Gᶜ.Adj d₂ e₃ ∧ Gᶜ.Adj e₂ d₁ ∧
      Gᶜ.Adj e₂ f₁ ∧ Gᶜ.Adj d₁ f₂ ∧ Gᶜ.Adj d₁ e₃ ∧ Gᶜ.Adj f₁ e₃ ∧ Gᶜ.Adj f₂ e₃
theorem S61e_disj {V : Type*} {G : SimpleGraph V} {L : List V} {a z e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V}
    (cfg : S61eCfg G L a z e₁ d₂ e₂ d₁ f₁ f₂ e₃) (u v w x : Fin 4) (hne : s(u, v) ≠ s(w, x)) (y : V)
    (hy : y ∈ S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u v) (hy' : y ∈ S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ w x) : False := by
  have h1 := S61e_cls L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u v y hy
  have h2 := S61e_cls L e₁ d₂ e₂ d₁ f₁ f₂ e₃ w x y hy'
  obtain ⟨D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, D12, D13, D14, D15, D16, D17, D18, D19, D20, D21⟩ := cfg.D
  have := cfg.ne1L; have := cfg.nd2L; have := cfg.ne2L; have := cfg.nd1L; have := cfg.nf1L
  have := cfg.nf2L; have := cfg.ne3L
  rcases h1 with ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ <;>
  rcases h2 with ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ <;>
  first
    | exact hne (s1.trans s2.symm)
    | (subst h2; first | exact absurd h1 (by assumption) | exact absurd h1.symm (by assumption))
    | (subst h1; first | exact absurd h2 (by assumption) | exact absurd h2.symm (by assumption))
    | (rw [h1] at h2; first | exact absurd h2 (by assumption) | exact absurd h2.symm (by assumption))
theorem S61e_p3 {V : Type*} {G : SimpleGraph V} {L : List V} {a z e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V}
    (cfg : S61eCfg G L a z e₁ d₂ e₂ d₁ f₁ f₂ e₃) (u v w x : Fin 4) (huv : u ≠ v) (hwx : w ≠ x)
    (h1 : u ≠ w) (h2 : u ≠ x) (h3 : v ≠ w) (h4 : v ≠ x) (y : V)
    (hy : y ∈ S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u v) (y' : V)
    (hy' : y' ∈ S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ w x) : ¬ Gᶜ.Adj y y' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := cfg.hadj
  have nc : ∀ x y, G.Adj x y → ¬ Gᶜ.Adj x y := fun x y h h' => ((SimpleGraph.compl_adj G x y).1 h').2 h
  have n1 := nc _ _ a1; have n2 := nc _ _ a2; have n3 := nc _ _ a3; have n4 := nc _ _ a4
  have n5 := nc _ _ a5; have n6 := nc _ _ a6; have n7 := nc _ _ a7; have n8 := nc _ _ a8
  have n9 := nc _ _ a9; have n10 := nc _ _ a10; have n11 := nc _ _ a11
  have m1 := nc _ _ a1.symm; have m2 := nc _ _ a2.symm; have m3 := nc _ _ a3.symm
  have m4 := nc _ _ a4.symm; have m5 := nc _ _ a5.symm; have m6 := nc _ _ a6.symm
  have m7 := nc _ _ a7.symm; have m8 := nc _ _ a8.symm; have m9 := nc _ _ a9.symm
  have m10 := nc _ _ a10.symm; have m11 := nc _ _ a11.symm
  have qe3 := cfg.qe3
  clear nc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;> simp at huv hwx h1 h2 h3 h4 <;>
    simp only [S61eP, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false] at hy hy' <;>
    first
      | (rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> assumption)
      | (rcases hy with rfl <;> rcases hy' with rfl <;> assumption)
      | (rcases hy' with rfl; exact qe3 y hy)
      | (rcases hy with rfl; exact fun h => qe3 y' hy' h.symm)
theorem S61e_p4 {V : Type*} {G : SimpleGraph V} {L : List V} {a z e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V}
    (cfg : S61eCfg G L a z e₁ d₂ e₂ d₁ f₁ f₂ e₃) (u v w : Fin 4) (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (y : V) (hy : y ∈ S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u v) (y' : V)
    (hy' : y' ∈ S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u w) :
    (Gᶜ.Adj y y' ↔ (S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u v).head? = some y ∧
      (S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u w).head? = some y') := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := cfg.hadj
  have nc : ∀ x y, G.Adj x y → ¬ Gᶜ.Adj x y := fun x y h h' => ((SimpleGraph.compl_adj G x y).1 h').2 h
  have n1 := nc _ _ a1; have n2 := nc _ _ a2; have n3 := nc _ _ a3; have n4 := nc _ _ a4
  have n5 := nc _ _ a5; have n6 := nc _ _ a6; have n7 := nc _ _ a7; have n8 := nc _ _ a8
  have n9 := nc _ _ a9; have n10 := nc _ _ a10; have n11 := nc _ _ a11
  have m1 := nc _ _ a1.symm; have m2 := nc _ _ a2.symm; have m3 := nc _ _ a3.symm
  have m4 := nc _ _ a4.symm; have m5 := nc _ _ a5.symm; have m6 := nc _ _ a6.symm
  have m7 := nc _ _ a7.symm; have m8 := nc _ _ a8.symm; have m9 := nc _ _ a9.symm
  have m10 := nc _ _ a10.symm; have m11 := nc _ _ a11.symm
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := cfg.c
  obtain ⟨D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, D12, D13, D14, D15, D16, D17, D18, D19, D20, D21⟩ := cfg.D
  have hL0 := cfg.hL0; have hLz := cfg.hLz
  have qe1 := cfg.qe1; have qd2 := cfg.qd2; have qe2 := cfg.qe2; have qd1 := cfg.qd1
  have qf1 := cfg.qf1; have qf2 := cfg.qf2
  have qe1' : ∀ y ∈ L, (Gᶜ.Adj e₁ y ↔ y = a) := fun y hy => by rw [SimpleGraph.adj_comm]; exact qe1 y hy
  have qd2' : ∀ y ∈ L, (Gᶜ.Adj d₂ y ↔ y = a) := fun y hy => by rw [SimpleGraph.adj_comm]; exact qd2 y hy
  have qe2' : ∀ y ∈ L, (Gᶜ.Adj e₂ y ↔ y = z) := fun y hy => by rw [SimpleGraph.adj_comm]; exact qe2 y hy
  have qd1' : ∀ y ∈ L, (Gᶜ.Adj d₁ y ↔ y = z) := fun y hy => by rw [SimpleGraph.adj_comm]; exact qd1 y hy
  have qf1' : ∀ y ∈ L, ¬ Gᶜ.Adj f₁ y := fun y hy h => qf1 y hy h.symm
  have qf2' : ∀ y ∈ L, ¬ Gᶜ.Adj f₂ y := fun y hy h => qf2 y hy h.symm
  have hLz' : L.reverse.head? = some z := hLz
  clear nc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hLz
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp at huv huw hvw <;>
    simp only [S61eP, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, List.mem_cons, List.not_mem_nil, or_false, List.head?_cons, hL0, hLz',
      Option.some.injEq] at hy hy' ⊢ <;>
    first
      | (rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;>
          simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c1.symm, c2.symm, c3.symm, c4.symm, c5.symm,
            c6.symm, c7.symm, c8.symm, c9.symm, c10.symm, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11,
            m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11,
            D12, D13, D14, D15, D16, D17, D18, D19, D20, D21, D1.symm, D2.symm, D3.symm, D4.symm,
            D5.symm, D6.symm, D7.symm, D8.symm, D9.symm, D10.symm, D11.symm, D12.symm, D13.symm,
            D14.symm, D15.symm, D16.symm, D17.symm, D18.symm, D19.symm, D20.symm, D21.symm])
      | (rcases hy with rfl | rfl <;>
          (try simp only [List.mem_reverse] at hy') <;>
          simp [hy', qe1, qd2, qe2, qd1, qf1, qf2, qe1', qd2', qe2', qd1', qf1', qf2', eq_comm, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11,
            D12, D13, D14, D15, D16, D17, D18, D19, D20, D21, D1.symm, D2.symm, D3.symm, D4.symm,
            D5.symm, D6.symm, D7.symm, D8.symm, D9.symm, D10.symm, D11.symm, D12.symm, D13.symm,
            D14.symm, D15.symm, D16.symm, D17.symm, D18.symm, D19.symm, D20.symm, D21.symm])
      | (rcases hy' with rfl | rfl <;>
          (try simp only [List.mem_reverse] at hy) <;>
          simp [hy, qe1, qd2, qe2, qd1, qf1, qf2, qe1', qd2', qe2', qd1', qf1', qf2', eq_comm, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11,
            D12, D13, D14, D15, D16, D17, D18, D19, D20, D21, D1.symm, D2.symm, D3.symm, D4.symm,
            D5.symm, D6.symm, D7.symm, D8.symm, D9.symm, D10.symm, D11.symm, D12.symm, D13.symm,
            D14.symm, D15.symm, D16.symm, D17.symm, D18.symm, D19.symm, D20.symm, D21.symm])
theorem S61e_len1 {V : Type*} (L : List V) (e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V) (hL : 3 ≤ L.length)
    (u v : Fin 4) (h : (S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u v).length = 1) :
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> simp [S61eP] at h ⊢ <;> omega
theorem S61e_nondeg {V : Type*} (L : List V) (e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V) (hL : 3 ≤ L.length) :
    ¬ IsDegenerateApp (⊤ : SimpleGraph (Fin 4)) (S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃) := by
  rintro (⟨-, a, b, c, d, hab, hac, had, hbc, hbd, hcd, l1, l2, l3, l4⟩ | ⟨hK, -⟩)
  · have k1 := S61e_len1 L e₁ d₂ e₂ d₁ f₁ f₂ e₃ hL _ _ l1
    have k2 := S61e_len1 L e₁ d₂ e₂ d₁ f₁ f₂ e₃ hL _ _ l2
    have k3 := S61e_len1 L e₁ d₂ e₂ d₁ f₁ f₂ e₃ hL _ _ l3
    have k4 := S61e_len1 L e₁ d₂ e₂ d₁ f₁ f₂ e₃ hL _ _ l4
    clear l1 l2 l3 l4
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp at hab hac had hbc hbd hcd k1 k2 k3 k4
  · exact hK ⟨SimpleGraph.Iso.refl⟩
theorem S61e_transport {W W' V : Type*} (J : SimpleGraph W) (J' : SimpleGraph W') (φ : J ≃g J')
    (G : SimpleGraph V) (P : W' → W' → List V) (hP : IsAppearance J' G P)
    (hO : IsOvershadowed J' G P) :
    ∃ R : W → W → List V, IsAppearance J G R ∧ IsOvershadowed J G R := by
  have hadj : ∀ u v, J.Adj u v ↔ J'.Adj (φ u) (φ v) := fun u v => φ.map_adj_iff.symm
  obtain ⟨h1, h2, h3, h4, col, h5⟩ := hP
  refine ⟨fun u v => P (φ u) (φ v), ⟨fun u v huv => h1 _ _ ((hadj u v).1 huv), ?_, ?_, ?_,
    ⟨col ∘ φ, fun u v huv => h5 _ _ ((hadj u v).1 huv)⟩⟩, ?_⟩
  · intro u v w x huv hwx hne
    refine h2 _ _ _ _ ((hadj _ _).1 huv) ((hadj _ _).1 hwx) ?_
    intro h
    apply hne
    have := congrArg (Sym2.map φ.symm) h
    simpa using this
  · intro u v w x huv hwx a b c d
    exact h3 _ _ _ _ ((hadj _ _).1 huv) ((hadj _ _).1 hwx) (φ.injective.ne a) (φ.injective.ne b)
      (φ.injective.ne c) (φ.injective.ne d)
  · intro u v w huv huw hvw
    exact h4 _ _ _ ((hadj _ _).1 huv) ((hadj _ _).1 huw) (φ.injective.ne hvw)
  · obtain ⟨c₁, c₂, hc, hod, h3', y, hy1, hy2⟩ := hO
    have hN : ∀ c, appN J (fun u v => P (φ u) (φ v)) (φ.symm c) = appN J' P c := by
      intro c
      ext x
      constructor
      · rintro ⟨u, hu, hh⟩
        refine ⟨φ u, ?_, ?_⟩
        · have := (hadj _ _).1 hu; simpa using this
        · simpa using hh
      · rintro ⟨u, hu, hh⟩
        refine ⟨φ.symm u, ?_, ?_⟩
        · rw [hadj]; simpa using hu
        · simpa using hh
    refine ⟨φ.symm c₁, φ.symm c₂, ?_, ?_, ?_, y, ?_, ?_⟩
    · rw [hadj]; simpa using hc
    · simpa using hod
    · simpa using h3'
    · rw [hN]; exact hy1
    · rw [hN]; exact hy2
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : SimpleGraph W) (hJ : IsK4Graph J)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ3 : 3 ≤ Q.length) (hodd : Odd Q.length)
    (e₁ d₂ e₂ d₁ f₁ f₂ e₃ g : V)
    (hX₁ : ∀ x ∈ [e₁, d₂], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y)
    (hX₂ : ∀ x ∈ [e₂, d₁], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y)
    (hX : ∀ x ∈ [f₁, f₂, e₃], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y)
    (hne : e₁ ≠ d₂ ∧ e₂ ≠ d₁ ∧ f₁ ≠ e₃ ∧ f₂ ≠ e₃)
    (hadj : G.Adj e₁ d₁ ∧ G.Adj e₁ e₂ ∧ G.Adj e₁ f₁ ∧ G.Adj e₁ e₃ ∧ G.Adj f₂ d₂ ∧ G.Adj f₂ e₂ ∧
      G.Adj f₂ f₁ ∧ G.Adj d₂ d₁ ∧ G.Adj d₂ e₂ ∧ G.Adj d₁ f₁ ∧ G.Adj e₂ e₃)
    (hnon : ¬ G.Adj e₁ d₂ ∧ ¬ G.Adj e₁ f₂ ∧ ¬ G.Adj d₂ f₁ ∧ ¬ G.Adj d₂ e₃ ∧ ¬ G.Adj e₂ d₁ ∧
      ¬ G.Adj e₂ f₁ ∧ ¬ G.Adj d₁ f₂ ∧ ¬ G.Adj d₁ e₃ ∧ ¬ G.Adj f₁ e₃ ∧ ¬ G.Adj f₂ e₃)
    (hg : ∀ x ∈ [e₁, d₂, e₂, d₁], g ≠ x ∧ ¬ G.Adj g x) :
    ∃ R' : W → W → List V, IsAppearance J Gᶜ R' ∧ IsOvershadowed J Gᶜ R' := by
  classical
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hQ.1
  set z := (a :: t).getLast (by simp) with hz
  have hdl : (a :: t).dropLast ++ [z] = a :: t := List.dropLast_append_getLast _
  have hzl : (a :: t).getLast? = some z := List.getLast?_eq_some_getLast (by simp)
  have hnd : (a :: t).Nodup := hQ.2.1
  have haz : a ≠ z := by
    intro h
    have : (a :: t).dropLast ++ [z] = a :: t := hdl
    rw [← h] at this
    have hl := congrArg List.length this
    simp at hl
    have hmem : a ∈ (a :: t).dropLast := by
      rcases t with _ | ⟨b, t⟩
      · simp at hQ3
      · simp
    rw [← hdl, List.nodup_append] at hnd
    exact hnd.2.2 a hmem a (by simp [h]) rfl
  obtain ⟨hadj1, hadj2, hadj3, hadj4, hadj5, hadj6, hadj7, hadj8, hadj9, hadj10, hadj11⟩ := hadj
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10⟩ := hnon
  obtain ⟨ne1, ne2, ne3, ne4⟩ := hne
  have hca : ∀ x y : V, Gᶜ.Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y := fun x y => SimpleGraph.compl_adj G x y
  have X1q : ∀ x ∈ [e₁, d₂], x ∉ a :: t ∧ ∀ y ∈ a :: t, (Gᶜ.Adj x y ↔ y = a) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hX₁ x hx
    refine ⟨h1, fun y hy => ?_⟩
    rw [hca]
    constructor
    · rintro ⟨-, hn⟩
      rcases List.mem_cons.1 hy with h | h
      · exact h
      · exact absurd (h2 y h) hn
    · rintro rfl
      exact ⟨fun h => h1 (h ▸ hy), h3 _ rfl⟩
  have X2q : ∀ x ∈ [e₂, d₁], x ∉ a :: t ∧ ∀ y ∈ a :: t, (Gᶜ.Adj x y ↔ y = z) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hX₂ x hx
    refine ⟨h1, fun y hy => ?_⟩
    rw [hca]
    constructor
    · rintro ⟨-, hn⟩
      rw [← hdl] at hy
      rcases List.mem_append.1 hy with h | h
      · exact absurd (h2 y h) hn
      · simpa using h
    · rintro rfl
      exact ⟨fun h => h1 (h ▸ (List.getLast_mem _)), h3 _ hzl⟩
  have X0q : ∀ x ∈ [f₁, f₂, e₃], x ∉ a :: t ∧ ∀ y ∈ a :: t, ¬ Gᶜ.Adj x y := by
    intro x hx
    obtain ⟨h1, h2⟩ := hX x hx
    exact ⟨h1, fun y hy h => ((hca x y).1 h).2 (h2 y hy)⟩
  obtain ⟨ne1Q, qe1⟩ := X1q e₁ (by simp)
  obtain ⟨nd2Q, qd2⟩ := X1q d₂ (by simp)
  obtain ⟨ne2Q, qe2⟩ := X2q e₂ (by simp)
  obtain ⟨nd1Q, qd1⟩ := X2q d₁ (by simp)
  obtain ⟨nf1Q, qf1⟩ := X0q f₁ (by simp)
  obtain ⟨nf2Q, qf2⟩ := X0q f₂ (by simp)
  obtain ⟨ne3Q, qe3⟩ := X0q e₃ (by simp)
  have hGa : ∀ y ∈ a :: t, G.Adj f₂ y := (hX f₂ (by simp)).2
  have da : a ∈ a :: t := by simp
  have e1f2 : e₁ ≠ f₂ := by
    intro h; have := (qe1 a da).2 rfl; rw [h] at this; exact qf2 a da this
  have d2f1 : d₂ ≠ f₁ := by
    intro h; have := (qd2 a da).2 rfl; rw [h] at this; exact qf1 a da this
  have d2e3 : d₂ ≠ e₃ := by
    intro h; have := (qd2 a da).2 rfl; rw [h] at this; exact qe3 a da this
  have zQ : z ∈ a :: t := List.getLast_mem _
  have e2f1 : e₂ ≠ f₁ := by
    intro h; have := (qe2 z zQ).2 rfl; rw [h] at this; exact qf1 z zQ this
  have d1f2 : d₁ ≠ f₂ := by
    intro h; have := (qd1 z zQ).2 rfl; rw [h] at this; exact qf2 z zQ this
  have d1e3 : d₁ ≠ e₃ := by
    intro h; have := (qd1 z zQ).2 rfl; rw [h] at this; exact qe3 z zQ this
  have c1 : Gᶜ.Adj e₁ d₂ := (hca _ _).2 ⟨ne1, hn1⟩
  have c2 : Gᶜ.Adj e₁ f₂ := (hca _ _).2 ⟨e1f2, hn2⟩
  have c3 : Gᶜ.Adj d₂ f₁ := (hca _ _).2 ⟨d2f1, hn3⟩
  have c4 : Gᶜ.Adj d₂ e₃ := (hca _ _).2 ⟨d2e3, hn4⟩
  have c5 : Gᶜ.Adj e₂ d₁ := (hca _ _).2 ⟨ne2, hn5⟩
  have c6 : Gᶜ.Adj e₂ f₁ := (hca _ _).2 ⟨e2f1, hn6⟩
  have c7 : Gᶜ.Adj d₁ f₂ := (hca _ _).2 ⟨d1f2, hn7⟩
  have c8 : Gᶜ.Adj d₁ e₃ := (hca _ _).2 ⟨d1e3, hn8⟩
  have c9 : Gᶜ.Adj f₁ e₃ := (hca _ _).2 ⟨ne3, hn9⟩
  have c10 : Gᶜ.Adj f₂ e₃ := (hca _ _).2 ⟨ne4, hn10⟩
  have nc : ∀ x y, G.Adj x y → ¬ Gᶜ.Adj x y := fun x y h h' => ((hca x y).1 h').2 h
  have n1 := nc _ _ hadj1
  have n2 := nc _ _ hadj2
  have n3 := nc _ _ hadj3
  have n4 := nc _ _ hadj4
  have n5 := nc _ _ hadj5
  have n6 := nc _ _ hadj6
  have n7 := nc _ _ hadj7
  have n8 := nc _ _ hadj8
  have n9 := nc _ _ hadj9
  have n10 := nc _ _ hadj10
  have n11 := nc _ _ hadj11
  have D : e₁ ≠ d₂ ∧ e₁ ≠ e₂ ∧ e₁ ≠ d₁ ∧ e₁ ≠ f₁ ∧ e₁ ≠ f₂ ∧ e₁ ≠ e₃ ∧ d₂ ≠ e₂ ∧ d₂ ≠ d₁ ∧
      d₂ ≠ f₁ ∧ d₂ ≠ f₂ ∧ d₂ ≠ e₃ ∧ e₂ ≠ d₁ ∧ e₂ ≠ f₁ ∧ e₂ ≠ f₂ ∧ e₂ ≠ e₃ ∧ d₁ ≠ f₁ ∧
      d₁ ≠ f₂ ∧ d₁ ≠ e₃ ∧ f₁ ≠ f₂ ∧ f₁ ≠ e₃ ∧ f₂ ≠ e₃ :=
    ⟨ne1, hadj2.ne, hadj1.ne, hadj3.ne, e1f2, hadj4.ne, hadj9.ne, hadj8.ne, d2f1, hadj5.ne.symm,
      d2e3, ne2, e2f1, hadj6.ne.symm, hadj11.ne, hadj10.ne, d1f2, d1e3, hadj7.ne.symm, ne3, ne4⟩
  obtain ⟨D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, D12, D13, D14, D15, D16, D17, D18, D19, D20, D21⟩ := D
  have hL0 : (a :: t).head? = some a := rfl
  have hLz : (a :: t).reverse.head? = some z := by rw [List.head?_reverse]; exact hzl
  have hQr : IsInducedPath Gᶜ (a :: t).reverse := SPGT.S61eL.ip_rev hQ
  have hlen : ((a :: t).length : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.2 hodd
  have qe1' : ∀ y ∈ a :: t, (Gᶜ.Adj y e₁ ↔ y = a) := fun y hy => by rw [SimpleGraph.adj_comm]; exact qe1 y hy
  have qd2' : ∀ y ∈ a :: t, (Gᶜ.Adj y d₂ ↔ y = a) := fun y hy => by rw [SimpleGraph.adj_comm]; exact qd2 y hy
  have qe2' : ∀ y ∈ a :: t, (Gᶜ.Adj y e₂ ↔ y = z) := fun y hy => by rw [SimpleGraph.adj_comm]; exact qe2 y hy
  have qd1' : ∀ y ∈ a :: t, (Gᶜ.Adj y d₁ ↔ y = z) := fun y hy => by rw [SimpleGraph.adj_comm]; exact qd1 y hy
  have qf1' : ∀ y ∈ a :: t, ¬ Gᶜ.Adj y f₁ := fun y hy h => qf1 y hy h.symm
  have qf2' : ∀ y ∈ a :: t, ¬ Gᶜ.Adj y f₂ := fun y hy h => qf2 y hy h.symm
  have qe3' : ∀ y ∈ a :: t, ¬ Gᶜ.Adj y e₃ := fun y hy h => qe3 y hy h.symm
  have hL3 : 3 ≤ (a :: t).length := hQ3
  clear_value z
  have gc : ∀ x ∈ [e₁, d₂, e₂, d₁], Gᶜ.Adj g x := fun x hx => (hca _ _).2 (hg x hx)
  have gc1 := gc e₁ (by simp)
  have gc2 := gc d₂ (by simp)
  have gc3 := gc e₂ (by simp)
  have gc4 := gc d₁ (by simp)
  clear hz hdl hzl hX₁ hX₂ hX X1q X2q X0q hGa hnd hg gc
  generalize hLdef : a :: t = L at *
  have cfg : S61eCfg G L a z e₁ d₂ e₂ d₁ f₁ f₂ e₃ :=
    { ne1L := ne1Q, nd2L := nd2Q, ne2L := ne2Q, nd1L := nd1Q, nf1L := nf1Q, nf2L := nf2Q,
      ne3L := ne3Q, hL0 := hL0, hLz := hLz, qe1 := qe1', qd2 := qd2', qe2 := qe2', qd1 := qd1',
      qf1 := qf1', qf2 := qf2', qe3 := qe3',
      D := ⟨D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, D12, D13, D14, D15, D16, D17, D18, D19,
        D20, D21⟩
      hadj := ⟨hadj1, hadj2, hadj3, hadj4, hadj5, hadj6, hadj7, hadj8, hadj9, hadj10, hadj11⟩
      c := ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ }
  have hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ (S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃) := by
    refine ⟨?_, fun u v w x _ _ hne y hy hy' => S61e_disj cfg u v w x hne y hy hy',
      fun u v w x huv hwx h1 h2 h3 h4 y hy y' hy' =>
        S61e_p3 cfg u v w x huv.ne hwx.ne h1 h2 h3 h4 y hy y' hy',
      fun u v w huv huw hvw y hy y' hy' => S61e_p4 cfg u v w huv.ne huw.ne hvw y hy y' hy',
      ⟨![0, 1, 0, 1], ?_⟩⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp at huv <;> simp only [S61eP] <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
          Matrix.cons_val_one, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.singleton_append, and_true]
      all_goals first
        | exact hQ | exact hQr | exact S61e_ip_single _ _ | exact S61e_ip_pair _ _ _ c2
        | exact S61e_ip_pair _ _ _ c2.symm | exact S61e_ip_pair _ _ _ c6
        | exact S61e_ip_pair _ _ _ c6.symm
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp at huv <;>
        simp [S61eP, hlen] <;> decide
  have hO : IsOvershadowed (⊤ : SimpleGraph (Fin 4)) Gᶜ (S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃) := by
    refine ⟨0, 1, by simp, ?_, ?_, g, ?_, ?_⟩
    · simp only [S61eP, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ZMod.natCast_eq_one_iff_odd.1 hlen
    · simpa [S61eP] using hL3
    · refine (Set.ncard_le_ncard (t := {a}) ?_ (Set.finite_singleton a)).trans (by simp)
      rintro x ⟨⟨u, hu, hh⟩, hn⟩
      fin_cases u <;> simp [S61eP] at hu hh ⊢
      · rw [hL0] at hh; exact (Option.some_inj.1 hh).symm
      · exact absurd (hh ▸ gc1) hn
      · exact absurd (hh ▸ gc2) hn
    · refine (Set.ncard_le_ncard (t := {z}) ?_ (Set.finite_singleton z)).trans (by simp)
      rintro x ⟨⟨u, hu, hh⟩, hn⟩
      fin_cases u <;> simp [S61eP] at hu hh ⊢
      · rw [List.head?_reverse] at hLz; rw [hLz] at hh; exact (Option.some_inj.1 hh).symm
      · exact absurd (hh ▸ gc4) hn
      · exact absurd (hh ▸ gc3) hn
  obtain ⟨φ⟩ := hJ
  exact S61e_transport J ⊤ φ Gᶜ _ hP hO
