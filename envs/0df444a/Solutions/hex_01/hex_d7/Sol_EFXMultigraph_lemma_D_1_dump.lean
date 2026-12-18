-- Prove2me | solution 1 for EFXMultigraph.lemma_D_1_dump
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:49:31.704846+00:00
-- url     : https://prove2.me/submissions/f0820dc4-bec8-4495-a96c-eff242e70a20

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_c1.hex_7c.Thm_EFXMultigraph_lemma_5_4

set_option autoImplicit false

open Classical


set_option autoImplicit false

open Classical

namespace EFXMultigraph.DD

open EFXMultigraph

variable {n m : ℕ}

/-- The decision for one pair of agents: bundle `A` goes to `ra`, bundle `B` to `rb`. -/
structure PA (n m : ℕ) where
  A : Finset (Fin m)
  B : Finset (Fin m)
  ra : Fin n
  rb : Fin n

def pieceR (r : PA n m) (l : Fin n) : Finset (Fin m) :=
  (if l = r.ra then r.A else ∅) ∪ (if l = r.rb then r.B else ∅)

noncomputable def prG (R : Fin n → Fin n → PA n m) (x y : Fin n) : PA n m :=
  if x < y then R x y else R y x

noncomputable def dumpG (R : Fin n → Fin n → PA n m) : Alloc n m := fun l =>
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun xy => xy.1 < xy.2)).biUnion
    (fun xy => pieceR (R xy.1 xy.2) l)

def ABok (a b : Fin n → Fin n → Finset (Fin m)) (r : PA n m) (x y : Fin n) : Prop :=
  (r.A = a x y ∧ r.B = b x y) ∨ (r.A = a y x ∧ r.B = b y x)

lemma pieceR_left {A B : Finset (Fin m)} {u w : Fin n} (h : u ≠ w) :
    pieceR ⟨A, B, u, w⟩ u = A := by simp [pieceR, h]

lemma pieceR_right {A B : Finset (Fin m)} {u w : Fin n} (h : u ≠ w) :
    pieceR ⟨A, B, u, w⟩ w = B := by simp [pieceR, h.symm]

lemma pieceR_other {A B : Finset (Fin m)} {u w l : Fin n} (hu : l ≠ u) (hw : l ≠ w) :
    pieceR ⟨A, B, u, w⟩ l = ∅ := by simp [pieceR, hu, hw]

lemma pieceR_ra {P : PA n m} (hne : P.ra ≠ P.rb) : pieceR P P.ra = P.A := by
  simp [pieceR, hne]

lemma pieceR_rb {P : PA n m} (hne : P.ra ≠ P.rb) : pieceR P P.rb = P.B := by
  simp [pieceR, hne.symm]

lemma pieceR_none {P : PA n m} {l : Fin n} (h1 : l ≠ P.ra) (h2 : l ≠ P.rb) : pieceR P l = ∅ := by
  simp [pieceR, h1, h2]

lemma pieceR_cases {P : PA n m} (hne : P.ra ≠ P.rb) (l : Fin n) :
    pieceR P l = ∅ ∨ pieceR P l = P.A ∨ pieceR P l = P.B := by
  by_cases h1 : l = P.ra
  · subst h1; exact Or.inr (Or.inl (pieceR_ra hne))
  · by_cases h2 : l = P.rb
    · subst h2; exact Or.inr (Or.inr (pieceR_rb hne))
    · exact Or.inl (pieceR_none h1 h2)

lemma pieceR_disj {P : PA n m} (hne : P.ra ≠ P.rb) (hAB : Disjoint P.A P.B) {l l' : Fin n}
    (h : l ≠ l') : Disjoint (pieceR P l) (pieceR P l') := by
  unfold pieceR
  by_cases h1 : l = P.ra
  · subst h1
    have h3 : l' ≠ P.ra := fun e => h e.symm
    by_cases h4 : l' = P.rb
    · subst h4; simp [hne, hne.symm, hAB]
    · simp [h3, h4]
  · by_cases h2 : l = P.rb
    · subst h2
      have h4 : l' ≠ P.rb := fun e => h e.symm
      by_cases h3 : l' = P.ra
      · subst h3; simp [hne, hne.symm, hAB.symm]
      · simp [h3, h4]
    · simp [h1, h2]

section Graph

variable (Γ : Multigraph n m)

lemma Eij_comm (x y : Fin n) : Γ.Eij x y = Γ.Eij y x := by
  unfold Multigraph.Eij; congr 1; ext g; rw [Sym2.eq_swap]

lemma Eij_self (x : Fin n) : Γ.Eij x x = ∅ := by
  unfold Multigraph.Eij
  ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_disj (x y x' y' : Fin n) (h : s(x, y) ≠ s(x', y')) :
    Disjoint (Γ.Eij x y) (Γ.Eij x' y') := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact h (h1 ▸ h2)

lemma ends_rep (g : Fin m) : ∃ x y, x ≠ y ∧ Γ.ends g = s(x, y) := by
  have : ∀ z : Sym2 (Fin n), ∃ x y, z = s(x, y) := by
    intro z
    induction z using Sym2.ind with
    | h x y => exact ⟨x, y, rfl⟩
  obtain ⟨x, y, h⟩ := this (Γ.ends g)
  refine ⟨x, y, ?_, h⟩
  intro e; subst e; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma mem_Eij {g : Fin m} {x y : Fin n} : g ∈ Γ.Eij x y ↔ Γ.ends g = s(x, y) := by
  simp [Multigraph.Eij]

lemma mem_E {g : Fin m} {x : Fin n} : g ∈ Γ.E x ↔ x ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_sub_E (x y : Fin n) : Γ.Eij x y ⊆ Γ.E x := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left x y

lemma E_eq_biUnion (i : Fin n) :
    Γ.E i = (Finset.univ : Finset (Fin n)).biUnion (fun j => Γ.Eij i j) := by
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro hg; rw [mem_E] at hg
    obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.1 hg
    exact ⟨j, (mem_Eij Γ).2 hj⟩
  · rintro ⟨j, hj⟩; exact Eij_sub_E Γ i j hj

/-- Two different pairs of agents have disjoint edge sets. -/
lemma Eij_disj_of_ne (i j j' : Fin n) (h : j ≠ j') : Disjoint (Γ.Eij i j) (Γ.Eij i j') := by
  apply Eij_disj; intro e; exact h (Sym2.congr_right.1 e)

end Graph

section Generic

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (R : Fin n → Fin n → PA n m)

lemma prG_comm (x y : Fin n) (h : x ≠ y) : prG R x y = prG R y x := by
  unfold prG
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · simp [hxy, not_lt.2 hxy.le]
  · exact absurd hxy h
  · simp [hxy, not_lt.2 hxy.le]

lemma prG_eq_or (x y : Fin n) : prG R x y = R x y ∨ prG R x y = R y x := by
  unfold prG; split_ifs <;> simp

variable (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (hAB : ∀ x y, ABok a b (R x y) x y)
include hcov hAB

lemma prG_AB (x y : Fin n) : ABok a b (prG R x y) x y := by
  rcases prG_eq_or R x y with h | h <;> rw [h]
  · exact hAB x y
  · exact (hAB y x).symm

lemma prG_sub (x y : Fin n) : (prG R x y).A ⊆ Γ.Eij x y ∧ (prG R x y).B ⊆ Γ.Eij x y := by
  rcases prG_AB Γ a b R hcov hAB x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
  · rw [Eij_comm Γ x y, ← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩

lemma pc_sub (l x y : Fin n) : pieceR (prG R x y) l ⊆ Γ.Eij x y := by
  unfold pieceR
  obtain ⟨h1, h2⟩ := prG_sub Γ a b R hcov hAB x y
  apply Finset.union_subset
  · split_ifs
    · exact h1
    · exact Finset.empty_subset _
  · split_ifs
    · exact h2
    · exact Finset.empty_subset _

lemma pc_self (l x : Fin n) : pieceR (prG R x x) l = ∅ := by
  have := pc_sub Γ a b R hcov hAB l x x
  rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma pc_sub_dump (l x y : Fin n) : pieceR (prG R x y) l ⊆ dumpG R l := by
  intro g hg
  unfold dumpG
  rw [Finset.mem_biUnion]
  rcases lt_trichotomy x y with h | h | h
  · refine ⟨(x, y), by simp [h], ?_⟩
    unfold prG at hg; rw [if_pos h] at hg; exact hg
  · subst h; rw [pc_self Γ a b R hcov hAB] at hg; simp at hg
  · refine ⟨(y, x), by simp [h], ?_⟩
    rw [prG_comm R x y (ne_of_gt h)] at hg
    unfold prG at hg; rw [if_pos h] at hg; exact hg

lemma dump_inter_Eij (l i j : Fin n) : dumpG R l ∩ Γ.Eij i j = pieceR (prG R i j) l := by
  apply Finset.Subset.antisymm
  · intro g hg
    rw [Finset.mem_inter] at hg
    obtain ⟨hd, he⟩ := hg
    unfold dumpG at hd
    rw [Finset.mem_biUnion] at hd
    obtain ⟨⟨x, y⟩, hxy, hp⟩ := hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have hp' : g ∈ pieceR (prG R x y) l := by unfold prG; rw [if_pos hxy]; exact hp
    have hs := pc_sub Γ a b R hcov hAB l x y hp'
    rw [mem_Eij] at hs he
    rw [hs] at he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp'
    · rw [prG_comm R y x (ne_of_gt hxy)]; exact hp'
  · exact Finset.subset_inter (pc_sub_dump Γ a b R hcov hAB l i j) (pc_sub Γ a b R hcov hAB l i j)

lemma dump_inter_E (l i : Fin n) :
    dumpG R l ∩ Γ.E i = (Finset.univ : Finset (Fin n)).biUnion (fun j => pieceR (prG R i j) l) := by
  rw [E_eq_biUnion, Finset.inter_biUnion]
  congr 1; funext j
  exact dump_inter_Eij Γ a b R hcov hAB l i j

lemma dump_alloc (hne : ∀ x y, x ≠ y → (prG R x y).ra ≠ (prG R x y).rb)
    (hdab : ∀ i j, Disjoint (a i j) (b i j)) : IsAllocation (dumpG R) := by
  intro l l' hll
  rw [Finset.disjoint_left]
  intro g h1 h2
  obtain ⟨x, y, hxy, he⟩ := ends_rep Γ g
  have hg : g ∈ Γ.Eij x y := (mem_Eij Γ).2 he
  have k1 : g ∈ pieceR (prG R x y) l := by
    rw [← dump_inter_Eij Γ a b R hcov hAB]; exact Finset.mem_inter.2 ⟨h1, hg⟩
  have k2 : g ∈ pieceR (prG R x y) l' := by
    rw [← dump_inter_Eij Γ a b R hcov hAB]; exact Finset.mem_inter.2 ⟨h2, hg⟩
  have hAB' : Disjoint (prG R x y).A (prG R x y).B := by
    rcases prG_AB Γ a b R hcov hAB x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hdab x y
    · exact hdab y x
  exact Finset.disjoint_left.1 (pieceR_disj (hne x y hxy) hAB' hll) k1 k2

lemma dump_complete : IsComplete (dumpG R) := by
  unfold IsComplete allocated
  apply Finset.eq_univ_of_forall
  intro g
  obtain ⟨x, y, -, he⟩ := ends_rep Γ g
  have hg : g ∈ Γ.Eij x y := (mem_Eij Γ).2 he
  have hU : (prG R x y).A ∪ (prG R x y).B = Γ.Eij x y := by
    rcases prG_AB Γ a b R hcov hAB x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hcov x y
    · rw [hcov, Eij_comm]
  rw [← hU] at hg
  rw [Finset.mem_biUnion]
  rcases Finset.mem_union.1 hg with h | h
  · refine ⟨(prG R x y).ra, Finset.mem_univ _, pc_sub_dump Γ a b R hcov hAB _ x y ?_⟩
    unfold pieceR; simp [h]
  · refine ⟨(prG R x y).rb, Finset.mem_univ _, pc_sub_dump Γ a b R hcov hAB _ x y ?_⟩
    unfold pieceR; simp [h]

end Generic

/-! ## The dumping rules of Lemma D.1 -/

/-- Parameters of the dumping phase: the resent relation, a parent choice, the decisions
`R(u,v)`, and the agents `s, t, p⋆`. -/
structure Prm (n : ℕ) where
  res : Fin n → Fin n → Prop
  par : Fin n → Fin n
  Rd : Fin n → Fin n → Prop
  s : Fin n
  t : Fin n
  ps : Fin n

def isRes (P : Prm n) (u : Fin n) : Prop := ∃ k, P.res k u

section Rules

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (P : Prm n)

noncomputable def rootRule (x y : Fin n) : PA n m :=
  if X x ∩ Γ.Eij x y = a x y then ⟨a x y, b x y, x, y⟩
  else if X x ∩ Γ.Eij x y = b y x then ⟨a y x, b y x, y, x⟩
  else if X y ∩ Γ.Eij x y = a y x then ⟨a y x, b y x, y, x⟩
  else ⟨a x y, b x y, x, y⟩

/-- Who receives `b_{x,y}` when the root `x` dumps on a child `y` of another root (rule (iv)). -/
noncomputable def rcv (x y : Fin n) : Fin n :=
  if x = P.s then P.par y else if x = P.t then (if P.par y = P.s then P.ps else P.par y) else P.s

/-- Rule (vi) for two children `x, y` of different roots (the root of `y` is not `s`). -/
noncomputable def kids2 (x y : Fin n) : PA n m :=
  ⟨a x y, b x y, P.s,
    if P.par x = P.s then P.par y else if P.Rd x y then P.par x else P.par y⟩

noncomputable def rule (x y : Fin n) : PA n m :=
  if ¬ isRes P x ∧ ¬ isRes P y then
    (if x = P.s ∧ y ≠ P.t then ⟨a y x, b y x, y, x⟩
    else if y = P.s ∧ x ≠ P.t then ⟨a x y, b x y, x, y⟩
    else if y = P.s then rootRule Γ a b X y x else rootRule Γ a b X x y)
  else if ¬ isRes P x then
    (if P.res x y then ⟨a y x, b y x, y, x⟩ else ⟨a x y, b x y, x, rcv P x y⟩)
  else if ¬ isRes P y then
    (if P.res y x then ⟨a x y, b x y, x, y⟩ else ⟨a y x, b y x, y, rcv P y x⟩)
  else if P.par x = P.par y then
    ⟨a x y, b x y, P.par x, if P.par x = P.s then P.ps else P.s⟩
  else if P.par y = P.s then kids2 a b P y x else kids2 a b P x y

noncomputable def dump : Alloc n m := dumpG (rule Γ a b X P)

noncomputable def pp (x y : Fin n) : PA n m := prG (rule Γ a b X P) x y

lemma rootRule_AB (x y : Fin n) : ABok a b (rootRule Γ a b X x y) x y := by
  unfold rootRule ABok; split_ifs <;> simp

lemma rule_AB (x y : Fin n) : ABok a b (rule Γ a b X P x y) x y := by
  unfold rule
  split_ifs <;> first
    | exact rootRule_AB Γ a b X x y
    | exact (rootRule_AB Γ a b X y x).symm
    | (unfold kids2 ABok; simp)
    | (unfold ABok; simp)

end Rules

/-- Structural facts about the parameters. -/
structure PF (P : Prm n) : Prop where
  st : P.s ≠ P.t
  pss : P.ps ≠ P.s
  pst : P.ps ≠ P.t
  irr : ∀ x, ¬ P.res x x
  hpar : ∀ y, isRes P y → P.res (P.par y) y
  root : ∀ u w, P.res u w → ¬ isRes P u
  tnr : ∀ y, ¬ P.res P.t y
  snr : ¬ isRes P P.s
  tnr' : ¬ isRes P P.t
  psnr : ¬ isRes P P.ps

section Spec

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) {P : Prm n}

lemma ne_of_root {r q : Fin n} (hr : ¬ isRes P r) (hq : isRes P q) : q ≠ r := fun e => hr (e ▸ hq)

lemma PF.par_root (F : PF P) {y : Fin n} (hy : isRes P y) : ¬ isRes P (P.par y) :=
  F.root _ _ (F.hpar y hy)

lemma PF.par_ne_t (F : PF P) {y : Fin n} (hy : isRes P y) : P.par y ≠ P.t := by
  intro e; have := F.hpar y hy; rw [e] at this; exact F.tnr y this

lemma PF.rcv_ne (F : PF P) {x y : Fin n} (hy : isRes P y) (hxy : ¬ P.res x y) :
    rcv P x y ≠ x := by
  unfold rcv
  split_ifs with h1 h2 h3
  · intro e; rw [← e] at hxy; exact hxy (F.hpar y hy)
  · rw [h2]; exact F.pst
  · intro e; rw [← e] at hxy; exact hxy (F.hpar y hy)
  · exact fun e => h1 e.symm

lemma PF.rcv_root (F : PF P) {x y : Fin n} (hy : isRes P y) : ¬ isRes P (rcv P x y) := by
  unfold rcv
  split_ifs
  · exact F.par_root hy
  · exact F.psnr
  · exact F.par_root hy
  · exact F.snr

lemma PF.rcv_ne_t (F : PF P) {x y : Fin n} (hy : isRes P y) : rcv P x y ≠ P.t := by
  unfold rcv
  split_ifs
  · exact F.par_ne_t hy
  · exact F.pst
  · exact F.par_ne_t hy
  · exact F.st

/-- root `x` resents `y`. -/
lemma pp_rk (F : PF P) {x y : Fin n} (hx : ¬ isRes P x) (hxy : P.res x y) :
    pp Γ a b X P x y = ⟨a y x, b y x, y, x⟩ := by
  have hy : isRes P y := ⟨x, hxy⟩
  have hny : ¬ (¬ isRes P y) := fun h => h hy
  rcases prG_eq_or (rule Γ a b X P) x y with h | h <;> unfold pp <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy]
  · simp [hx, hy, hxy]

/-- root `x`, resented `y`, `x` does not resent `y`. -/
lemma pp_ro (F : PF P) {x y : Fin n} (hx : ¬ isRes P x) (hy : isRes P y) (hxy : ¬ P.res x y) :
    pp Γ a b X P x y = ⟨a x y, b x y, x, rcv P x y⟩ := by
  rcases prG_eq_or (rule Γ a b X P) x y with h | h <;> unfold pp <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy]
  · simp [hx, hy, hxy]

/-- two children of the same root. -/
lemma pp_kk (F : PF P) {x y : Fin n} (hx : isRes P x) (hy : isRes P y) (hp : P.par x = P.par y) :
    pp Γ a b X P x y =
        ⟨a x y, b x y, P.par x, if P.par x = P.s then P.ps else P.s⟩ ∨
    pp Γ a b X P x y =
        ⟨a y x, b y x, P.par x, if P.par x = P.s then P.ps else P.s⟩ := by
  rcases prG_eq_or (rule Γ a b X P) x y with h | h <;> unfold pp <;> rw [h] <;> unfold rule
  · left; simp [hx, hy, hp]
  · right; simp [hx, hy, hp]

/-- two children of different roots. -/
lemma pp_kd (F : PF P) {x y : Fin n} (hx : isRes P x) (hy : isRes P y) (hp : P.par x ≠ P.par y) :
    (pp Γ a b X P x y = kids2 a b P x y ∨ pp Γ a b X P x y = kids2 a b P y x) ∧
    (P.par x = P.s → pp Γ a b X P x y = kids2 a b P x y) ∧
    (P.par y = P.s → pp Γ a b X P x y = kids2 a b P y x) := by
  have hp' : P.par y ≠ P.par x := fun e => hp e.symm
  have e1 : rule Γ a b X P x y = if P.par y = P.s then kids2 a b P y x else kids2 a b P x y := by
    unfold rule; simp [hx, hy, hp]
  have e2 : rule Γ a b X P y x = if P.par x = P.s then kids2 a b P x y else kids2 a b P y x := by
    unfold rule; simp [hx, hy, hp']
  refine ⟨?_, fun hs => ?_, fun hs => ?_⟩
  · rcases prG_eq_or (rule Γ a b X P) x y with h | h <;> unfold pp <;> rw [h]
    · rw [e1]; split_ifs <;> simp
    · rw [e2]; split_ifs <;> simp
  · have hys : P.par y ≠ P.s := fun e => hp (hs.trans e.symm)
    rcases prG_eq_or (rule Γ a b X P) x y with h | h <;> unfold pp <;> rw [h]
    · rw [e1, if_neg hys]
    · rw [e2, if_pos hs]
  · have hxs : P.par x ≠ P.s := fun e => hp (e.trans hs.symm)
    rcases prG_eq_or (rule Γ a b X P) x y with h | h <;> unfold pp <;> rw [h]
    · rw [e1, if_pos hs]
    · rw [e2, if_neg hxs]

/-- the pair `(x, s)` of roots, `x ∉ {s, t}`. -/
lemma pp_rs (F : PF P) {x : Fin n} (hx : ¬ isRes P x) (hxs : x ≠ P.s) (hxt : x ≠ P.t) :
    pp Γ a b X P x P.s = ⟨a x P.s, b x P.s, x, P.s⟩ := by
  rcases prG_eq_or (rule Γ a b X P) x P.s with h | h <;> unfold pp <;> rw [h] <;> unfold rule
  · simp [hx, F.snr, hxs, hxt]
  · simp [hx, F.snr, hxs, hxt]

/-- the pair `(s, t)`. -/
lemma pp_st (F : PF P) : pp Γ a b X P P.s P.t = rootRule Γ a b X P.s P.t := by
  have hts : P.t ≠ P.s := fun e => F.st e.symm
  rcases prG_eq_or (rule Γ a b X P) P.s P.t with h | h <;> unfold pp <;> rw [h] <;> unfold rule
  · simp [F.snr, F.tnr', F.st, hts]
  · simp [F.snr, F.tnr', F.st, hts]

/-- generic roots pair (neither is `s`). -/
lemma pp_rr (F : PF P) {x y : Fin n} (hx : ¬ isRes P x) (hy : ¬ isRes P y) (hxs : x ≠ P.s)
    (hys : y ≠ P.s) :
    pp Γ a b X P x y = rootRule Γ a b X x y ∨ pp Γ a b X P x y = rootRule Γ a b X y x := by
  rcases prG_eq_or (rule Γ a b X P) x y with h | h <;> unfold pp <;> rw [h] <;> unfold rule
  · left; simp [hx, hy, hxs, hys]
  · right; simp [hx, hy, hxs, hys]

lemma rule_ne (F : PF P) {x y : Fin n} (hxy : x ≠ y) :
    (rule Γ a b X P x y).ra ≠ (rule Γ a b X P x y).rb := by
  have hyx : y ≠ x := fun e => hxy e.symm
  have hrr : ∀ u w : Fin n, u ≠ w → (rootRule Γ a b X u w).ra ≠ (rootRule Γ a b X u w).rb := by
    intro u w h; unfold rootRule; split_ifs <;> simp [h, Ne.symm h]
  have hk2 : ∀ u w : Fin n, P.par u ≠ P.par w → P.par w ≠ P.s →
      (kids2 a b P u w).ra ≠ (kids2 a b P u w).rb := by
    intro u w h hw
    unfold kids2; simp only
    split_ifs with h1 h2
    · exact fun e => hw e.symm
    · exact fun e => h1 e.symm
    · exact fun e => hw e.symm
  by_cases hx : isRes P x <;> by_cases hy : isRes P y
  · by_cases hp : P.par x = P.par y
    · have e : rule Γ a b X P x y =
          ⟨a x y, b x y, P.par x, if P.par x = P.s then P.ps else P.s⟩ := by
        unfold rule; simp [hx, hy, hp]
      rw [e]; simp only
      split_ifs with h
      · intro e'; exact F.pss (e'.symm.trans h)
      · exact h
    · by_cases hs : P.par y = P.s
      · have e : rule Γ a b X P x y = kids2 a b P y x := by
          unfold rule
          rw [if_neg (fun h => h.1 hx), if_neg (not_not.2 hx), if_neg (not_not.2 hy), if_neg hp,
            if_pos hs]
        rw [e]; exact hk2 y x (fun e' => hp e'.symm) (fun e' => hp (e'.trans hs.symm))
      · have e : rule Γ a b X P x y = kids2 a b P x y := by
          unfold rule
          rw [if_neg (fun h => h.1 hx), if_neg (not_not.2 hx), if_neg (not_not.2 hy), if_neg hp,
            if_neg hs]
        rw [e]; exact hk2 x y hp hs
  · have e : rule Γ a b X P x y =
        if P.res y x then ⟨a x y, b x y, x, y⟩ else ⟨a y x, b y x, y, rcv P y x⟩ := by
      unfold rule; simp [hx, hy]
    rw [e]; split_ifs with h
    · exact hxy
    · exact (F.rcv_ne hx h).symm
  · have e : rule Γ a b X P x y =
        if P.res x y then ⟨a y x, b y x, y, x⟩ else ⟨a x y, b x y, x, rcv P x y⟩ := by
      unfold rule; simp [hx, hy]
    rw [e]; split_ifs with h
    · exact hyx
    · exact (F.rcv_ne hy h).symm
  · have e : rule Γ a b X P x y =
        (if x = P.s ∧ y ≠ P.t then ⟨a y x, b y x, y, x⟩
        else if y = P.s ∧ x ≠ P.t then ⟨a x y, b x y, x, y⟩
        else if y = P.s then rootRule Γ a b X y x else rootRule Γ a b X x y) := by
      unfold rule; simp [hx, hy]
    rw [e]; split_ifs
    · exact hyx
    · exact hxy
    · exact hrr _ _ hyx
    · exact hrr _ _ hxy

end Spec

end EFXMultigraph.DD


set_option autoImplicit false

open Classical

namespace EFXMultigraph.DD

open EFXMultigraph

variable {n m : ℕ}

section T

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (P : Prm n)

/-- The facts about the true situation. -/
structure DF : Prop where
  hres : P.res = Resents U X
  pf : PF P
  hh : IsHeightOne U X
  sp : IsSupportPair U X P.s P.t

def R3 (r : PA n m) (p q : Fin n) : Prop :=
  (U.a p q ⊆ X p → U.a p q ⊆ pieceR r p) ∧
    (U.b q p ⊆ X p → U.a p q ⊆ pieceR r p ∨ U.b q p ⊆ pieceR r p)

variable {U X P}

lemma DF.isRes_iff (D : DF U X P) (y : Fin n) : isRes P y ↔ IsResented U X y := by
  unfold isRes IsResented; rw [D.hres]

lemma DF.unit (D : DF U X P) : ∀ i j, i ≠ j → X i ∩ I.graph.Eij i j = U.a i j ∨
    X i ∩ I.graph.Eij i j = U.b j i ∨ X i ∩ I.graph.Eij i j = ∅ := by
  intro i j hij
  exact (D.hh.1.2.1 i).1 j (fun e => hij e.symm)

lemma DF.alloc (D : DF U X P) : IsAllocation X := D.hh.1.1.1

lemma DF.basicX (D : DF U X P) {x y : Fin n} (h : P.res x y) : X y = U.a y x := by
  rw [D.hres] at h; exact D.hh.1.2.2.2 x y h

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_left

lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_right

lemma a_sub' (i j : Fin n) : U.a i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact a_sub i j

lemma b_sub' (i j : Fin n) : U.b i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact b_sub i j

lemma a_self (i : Fin n) : U.a i i = ∅ := by
  have := a_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma b_self (i : Fin n) : U.b i i = ∅ := by
  have := b_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma DF.Xs_sub (D : DF U X P) : X P.s ⊆ I.graph.Eij P.s P.t := by
  rcases D.sp.2.2.2 with h | h <;> rw [h]
  · exact a_sub _ _
  · exact b_sub' _ _

lemma DF.Xs_inter (D : DF U X P) {q : Fin n} (hq : q ≠ P.t) : X P.s ∩ I.graph.Eij P.s q = ∅ := by
  apply Finset.subset_empty.1
  intro g hg
  rw [Finset.mem_inter] at hg
  exact absurd (Finset.disjoint_left.1 (Eij_disj_of_ne I.graph P.s P.t q (fun e => hq e.symm))
    (D.Xs_sub hg.1) hg.2) (by simp)

variable (U X P)

lemma pcd (l i j : Fin n) :
    dump I.graph U.a U.b X P l ∩ I.graph.Eij i j = pieceR (pp I.graph U.a U.b X P i j) l :=
  dump_inter_Eij I.graph U.a U.b (rule I.graph U.a U.b X P) U.cover (rule_AB I.graph U.a U.b X P)
    l i j

lemma pcE (l i : Fin n) :
    dump I.graph U.a U.b X P l ∩ I.graph.E i =
      (Finset.univ : Finset (Fin n)).biUnion (fun j => pieceR (pp I.graph U.a U.b X P i j) l) :=
  dump_inter_E I.graph U.a U.b (rule I.graph U.a U.b X P) U.cover (rule_AB I.graph U.a U.b X P) l i

lemma pc_sub_dump' (l x y : Fin n) :
    pieceR (pp I.graph U.a U.b X P x y) l ⊆ dump I.graph U.a U.b X P l :=
  pc_sub_dump I.graph U.a U.b (rule I.graph U.a U.b X P) U.cover (rule_AB I.graph U.a U.b X P) l x y

lemma pc_sub' (l x y : Fin n) : pieceR (pp I.graph U.a U.b X P x y) l ⊆ I.graph.Eij x y :=
  pc_sub I.graph U.a U.b (rule I.graph U.a U.b X P) U.cover (rule_AB I.graph U.a U.b X P) l x y

lemma pc_self' (l x : Fin n) : pieceR (pp I.graph U.a U.b X P x x) l = ∅ :=
  pc_self I.graph U.a U.b (rule I.graph U.a U.b X P) U.cover (rule_AB I.graph U.a U.b X P) l x

lemma pp_comm (x y : Fin n) (h : x ≠ y) : pp I.graph U.a U.b X P x y = pp I.graph U.a U.b X P y x :=
  prG_comm _ x y h

lemma pp_AB (x y : Fin n) : ABok U.a U.b (pp I.graph U.a U.b X P x y) x y :=
  prG_AB I.graph U.a U.b (rule I.graph U.a U.b X P) U.cover (rule_AB I.graph U.a U.b X P) x y

variable {U X P}

lemma pp_ne (F : PF P) {x y : Fin n} (h : x ≠ y) :
    (pp I.graph U.a U.b X P x y).ra ≠ (pp I.graph U.a U.b X P x y).rb := by
  rcases prG_eq_or (rule I.graph U.a U.b X P) x y with e | e <;> unfold pp <;> rw [e]
  · exact rule_ne _ _ _ _ F h
  · exact rule_ne _ _ _ _ F (fun e' => h e'.symm)

lemma rootRule_recv (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (Y : Alloc n m)
    (x y : Fin n) :
    ((rootRule Γ a b Y x y).ra = x ∧ (rootRule Γ a b Y x y).rb = y) ∨
    ((rootRule Γ a b Y x y).ra = y ∧ (rootRule Γ a b Y x y).rb = x) := by
  unfold rootRule; split_ifs <;> simp

lemma pp_roots_recv (F : PF P) {x y : Fin n} (hx : ¬ isRes P x) (hy : ¬ isRes P y) :
    ((pp I.graph U.a U.b X P x y).ra = x ∧ (pp I.graph U.a U.b X P x y).rb = y) ∨
    ((pp I.graph U.a U.b X P x y).ra = y ∧ (pp I.graph U.a U.b X P x y).rb = x) := by
  have key : ∀ u w : Fin n, ¬ isRes P u → ¬ isRes P w →
      ((rule I.graph U.a U.b X P u w).ra = u ∧ (rule I.graph U.a U.b X P u w).rb = w) ∨
      ((rule I.graph U.a U.b X P u w).ra = w ∧ (rule I.graph U.a U.b X P u w).rb = u) := by
    intro u w hu hw
    unfold rule
    rw [if_pos ⟨hu, hw⟩]
    split_ifs
    · simp
    · simp
    · exact (rootRule_recv _ _ _ _ w u).symm
    · exact rootRule_recv _ _ _ _ u w
  rcases prG_eq_or (rule I.graph U.a U.b X P) x y with e | e <;> unfold pp <;> rw [e]
  · exact key x y hx hy
  · exact (key y x hy hx).symm

/-- A non-receiver gets nothing. -/
lemma pc_none {x y l : Fin n} (h1 : l ≠ (pp I.graph U.a U.b X P x y).ra)
    (h2 : l ≠ (pp I.graph U.a U.b X P x y).rb) : pieceR (pp I.graph U.a U.b X P x y) l = ∅ :=
  pieceR_none h1 h2

lemma sub_compl {A C D E Y Z : Finset (Fin m)} (hA : A ⊆ Y) (hAE : A ⊆ E) (hc : C ∪ D = E)
    (hC : C ⊆ Z) (hdis : Disjoint Z Y) : A ⊆ D := by
  intro g hg
  have := hAE hg
  rw [← hc] at this
  rcases Finset.mem_union.1 this with h | h
  · exact absurd (hA hg) (Finset.disjoint_left.1 hdis (hC h))
  · exact h

/-- Keep properties for `rootRule`. -/
lemma rootRule_R3 (D : DF U X P) {x y : Fin n} (hxy : x ≠ y) :
    R3 U X (rootRule I.graph U.a U.b X x y) x y ∧ R3 U X (rootRule I.graph U.a U.b X x y) y x := by
  have hyx : y ≠ x := fun e => hxy e.symm
  have hE : I.graph.Eij y x = I.graph.Eij x y := Eij_comm _ y x
  have hdis : Disjoint (X x) (X y) := D.alloc hxy
  have cxy := U.cover x y
  have cyx : U.a y x ∪ U.b y x = I.graph.Eij x y := by rw [U.cover, hE]
  unfold rootRule
  split_ifs with h1 h2 h3
  · refine ⟨⟨fun _ => by rw [pieceR_left hxy], fun _ => Or.inl (by rw [pieceR_left hxy])⟩,
      ⟨fun ha => ?_, fun _ => Or.inr (by rw [pieceR_right hxy])⟩⟩
    rw [pieceR_right hxy]
    exact sub_compl ha (a_sub' y x) cxy (by rw [← h1]; exact Finset.inter_subset_left) hdis
  · refine ⟨⟨fun ha => ?_, fun _ => Or.inr (by rw [pieceR_right hyx])⟩,
      ⟨fun _ => by rw [pieceR_left hyx], fun _ => Or.inl (by rw [pieceR_left hyx])⟩⟩
    rw [pieceR_right hyx, ← h2]
    exact Finset.subset_inter ha (a_sub x y)
  · refine ⟨⟨fun ha => ?_, fun _ => Or.inr (by rw [pieceR_right hyx])⟩,
      ⟨fun _ => by rw [pieceR_left hyx], fun _ => Or.inl (by rw [pieceR_left hyx])⟩⟩
    rw [pieceR_right hyx]
    exact sub_compl ha (a_sub x y) cyx (by rw [← h3]; exact Finset.inter_subset_left) hdis.symm
  · refine ⟨⟨fun _ => by rw [pieceR_left hxy], fun _ => Or.inl (by rw [pieceR_left hxy])⟩,
      ⟨fun ha => ?_, fun _ => Or.inr (by rw [pieceR_right hxy])⟩⟩
    rw [pieceR_right hxy]
    have hy := D.unit y x hyx
    rw [hE] at hy
    have hA : U.a y x ⊆ X y ∩ I.graph.Eij x y := Finset.subset_inter ha (a_sub' y x)
    rcases hy with e | e | e
    · exact absurd e h3
    · rw [e] at hA; exact hA
    · rw [e] at hA; exact hA.trans (Finset.empty_subset _)

/-- Keep properties for any pair of roots. -/
lemma pp_R3 (D : DF U X P) {p q : Fin n} (hp : ¬ isRes P p) (hq : ¬ isRes P q) (hpq : p ≠ q) :
    R3 U X (pp I.graph U.a U.b X P p q) p q := by
  have F := D.pf
  by_cases hps : p = P.s
  · subst hps
    by_cases hqt : q = P.t
    · subst hqt; rw [pp_st _ _ _ _ F]; exact (rootRule_R3 D hpq).1
    · rw [pp_comm _ _ _ _ _ hpq, pp_rs _ _ _ _ F hq (fun e => hpq e.symm) hqt]
      refine ⟨fun ha => ?_, fun _ => Or.inr (by rw [pieceR_right hpq.symm])⟩
      have : U.a P.s q ⊆ X P.s ∩ I.graph.Eij P.s q := Finset.subset_inter ha (a_sub _ _)
      rw [D.Xs_inter hqt] at this
      exact this.trans (Finset.empty_subset _)
  by_cases hqs : q = P.s
  · subst hqs
    by_cases hpt : p = P.t
    · subst hpt; rw [pp_comm _ _ _ _ _ hpq, pp_st _ _ _ _ F]; exact (rootRule_R3 D hpq.symm).2
    · rw [pp_rs _ _ _ _ F hp hps hpt]
      exact ⟨fun _ => by rw [pieceR_left hpq], fun _ => Or.inl (by rw [pieceR_left hpq])⟩
  rcases pp_rr _ _ _ _ F hp hq hps hqs with e | e <;> rw [e]
  · exact (rootRule_R3 D hpq).1
  · exact (rootRule_R3 D (fun e' => hpq e'.symm)).2

/-- What a resented agent receives: only from her resenters. -/
lemma pc_res (D : DF U X P) {q : Fin n} (hq : isRes P q) (x y : Fin n) :
    pieceR (pp I.graph U.a U.b X P x y) q ⊆ X q := by
  have F := D.pf
  by_cases hxy : x = y
  · subst hxy; rw [pc_self']; exact Finset.empty_subset _
  have side : ∀ u w : Fin n, u ≠ w → ¬ isRes P u → isRes P w →
      pieceR (pp I.graph U.a U.b X P u w) q ⊆ X q := by
    intro u w huw hu hw
    have hqu : q ≠ u := ne_of_root hu hq
    by_cases hr : P.res u w
    · rw [pp_rk _ _ _ _ F hu hr]
      by_cases hqw : q = w
      · subst hqw; rw [pieceR_left (fun e => hqu e), D.basicX hr]
      · rw [pieceR_other hqw hqu]; exact Finset.empty_subset _
    · rw [pp_ro _ _ _ _ F hu hw hr, pieceR_other hqu (ne_of_root (F.rcv_root hw) hq)]
      exact Finset.empty_subset _
  by_cases hx : isRes P x <;> by_cases hy : isRes P y
  · by_cases hp : P.par x = P.par y
    · rcases pp_kk _ _ _ _ F hx hy hp with e | e <;> rw [e] <;>
      · refine ((pieceR_other (ne_of_root (F.par_root hx) hq) ?_).le).trans (Finset.empty_subset _)
        split_ifs
        · exact ne_of_root F.psnr hq
        · exact ne_of_root F.snr hq
    · rcases (pp_kd _ _ _ _ F hx hy hp).1 with e | e <;> rw [e] <;> unfold kids2 <;>
      · refine ((pieceR_other (ne_of_root F.snr hq) ?_).le).trans (Finset.empty_subset _)
        split_ifs
        · first | exact ne_of_root (F.par_root hy) hq | exact ne_of_root (F.par_root hx) hq
        · first | exact ne_of_root (F.par_root hx) hq | exact ne_of_root (F.par_root hy) hq
        · first | exact ne_of_root (F.par_root hy) hq | exact ne_of_root (F.par_root hx) hq
  · rw [pp_comm _ _ _ _ _ hxy]; exact side y x (fun e => hxy e.symm) hy hx
  · exact side x y hxy hx hy
  · rcases pp_roots_recv F hx hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [pc_none (by rw [e1]; exact ne_of_root hx hq) (by rw [e2]; exact ne_of_root hy hq)]
      exact Finset.empty_subset _
    · rw [pc_none (by rw [e1]; exact ne_of_root hy hq) (by rw [e2]; exact ne_of_root hx hq)]
      exact Finset.empty_subset _

lemma dump_res (D : DF U X P) {q : Fin n} (hq : isRes P q) :
    dump I.graph U.a U.b X P q = X q := by
  have F := D.pf
  apply Finset.Subset.antisymm
  · intro g hg
    unfold dump dumpG at hg
    rw [Finset.mem_biUnion] at hg
    obtain ⟨⟨x, y⟩, hxy, h⟩ := hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have h' : g ∈ pieceR (pp I.graph U.a U.b X P x y) q := by
      unfold pp prG; rw [if_pos hxy]; exact h
    exact pc_res D hq x y h'
  · have hr := F.hpar q hq
    have hroot := F.par_root hq
    have := pp_rk I.graph U.a U.b X F hroot hr
    have hne : q ≠ P.par q := ne_of_root hroot hq
    rw [D.basicX hr]
    have h2 : pieceR (pp I.graph U.a U.b X P (P.par q) q) q = U.a q (P.par q) := by
      rw [this, pieceR_left hne]
    rw [← h2]; exact pc_sub_dump' _ _ _ _ _ _

/-- Two resenters of the same agent: then `b_{q,p} = a_{p,q}`. -/
lemma double_parent (D : DF U X P) {p r q : Fin n} (hp : P.res p q) (hr : P.res r q) (hpr : r ≠ p) :
    U.b q p = U.a p q := by
  have hX1 := D.basicX hp
  have hX2 := D.basicX hr
  have hpv : Resents U X p q := by rw [← D.hres]; exact hp
  have hempty : U.a q p = ∅ := by
    apply Finset.subset_empty.1
    intro g hg
    have g1 : g ∈ I.graph.Eij q p := a_sub q p hg
    have g2 : g ∈ I.graph.Eij q r := by
      have : g ∈ X q := by rw [hX1]; exact hg
      rw [hX2] at this; exact a_sub q r this
    exact absurd g2 (Finset.disjoint_left.1 (Eij_disj_of_ne I.graph q p r (fun e => hpr e.symm)) g1)
  have hbqp : U.b q p = I.graph.Eij p q := by
    rw [← Eij_comm, ← U.cover q p, hempty, Finset.empty_union]
  have hbpq : U.b p q = ∅ := by
    apply Finset.subset_empty.1
    intro g hg
    exfalso
    apply (U.feasible q p).1
    refine ⟨g, by rw [hbqp]; exact b_sub p q hg, ?_⟩
    have hsub : U.a p q ⊆ (U.b q p).erase g := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, by rw [hbqp]; exact a_sub p q hx⟩
      rintro rfl
      exact Finset.disjoint_left.1 (U.disjoint p q) hx hg
    calc I.v p (U.a q p) = I.v p ∅ := by rw [hempty]
      _ ≤ I.v p (X p) := I.mono p _ _ (Finset.empty_subset _)
      _ < I.v p (U.a p q) := hpv.2
      _ ≤ I.v p ((U.b q p).erase g) := I.mono p _ _ hsub
  rw [hbqp, ← U.cover p q, hbpq, Finset.union_empty]

lemma pieceR_of_ra {Q : PA n m} {l : Fin n} (h : Q.ra = l) (hne : Q.ra ≠ Q.rb) :
    pieceR Q l = Q.A := by rw [← h]; exact pieceR_ra hne

lemma pieceR_of_rb {Q : PA n m} {l : Fin n} (h : Q.rb = l) (hne : Q.ra ≠ Q.rb) :
    pieceR Q l = Q.B := by rw [← h]; exact pieceR_rb hne

lemma DF.Xs_inter_st (D : DF U X P) : X P.s ∩ I.graph.Eij P.s P.t = X P.s :=
  Finset.inter_eq_left.2 D.Xs_sub

lemma rootRule_st (D : DF U X P) :
    pieceR (rootRule I.graph U.a U.b X P.s P.t) P.t = I.graph.Eij P.s P.t \ X P.s ∧
    pieceR (rootRule I.graph U.a U.b X P.s P.t) P.s = X P.s := by
  have hst := D.pf.st
  have hts : P.t ≠ P.s := fun e => hst e.symm
  unfold rootRule
  rw [D.Xs_inter_st]
  rcases D.sp.2.2.2 with h | h
  · rw [if_pos h, pieceR_right hst, pieceR_left hst, h, ← U.cover,
      Finset.union_sdiff_cancel_left (U.disjoint _ _)]
    exact ⟨rfl, rfl⟩
  · by_cases h' : X P.s = U.a P.s P.t
    · rw [if_pos h', pieceR_right hst, pieceR_left hst, h', ← U.cover,
        Finset.union_sdiff_cancel_left (U.disjoint _ _)]
      exact ⟨rfl, rfl⟩
    · rw [if_neg h', if_pos h, pieceR_left hts, pieceR_right hts, h, Eij_comm, ← U.cover,
        Finset.union_sdiff_cancel_right (U.disjoint _ _)]
      exact ⟨rfl, rfl⟩

lemma rcv_t_ne_s (F : PF P) {y : Fin n} (hy : isRes P y) : rcv P P.t y ≠ P.s := by
  have hts : P.t ≠ P.s := fun e => F.st e.symm
  unfold rcv
  rw [if_neg hts, if_pos rfl]
  split_ifs with h
  · exact F.pss
  · exact h

/-- What `s` receives from the goods of `t`. -/
lemma pc_s_t (D : DF U X P) (j : Fin n) :
    pieceR (pp I.graph U.a U.b X P P.t j) P.s = if j = P.s then X P.s else ∅ := by
  have F := D.pf
  by_cases hjs : j = P.s
  · subst hjs
    rw [if_pos rfl, pp_comm _ _ _ _ _ (fun e => F.st e.symm), pp_st _ _ _ _ F]
    exact (rootRule_st D).2
  rw [if_neg hjs]
  by_cases hjt : j = P.t
  · subst hjt; exact pc_self' _ _ _ _ _
  by_cases hj : isRes P j
  · rw [pp_ro _ _ _ _ F F.tnr' hj (F.tnr j)]
    exact pieceR_other F.st (fun e => rcv_t_ne_s F hj e.symm)
  · rcases pp_roots_recv (U := U) (X := X) F F.tnr' hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact pc_none (by rw [e1]; exact F.st) (by rw [e2]; exact fun e => hjs e.symm)
    · exact pc_none (by rw [e1]; exact fun e => hjs e.symm) (by rw [e2]; exact F.st)

theorem dumpStructure (D : DF U X P) :
    DumpingStructure U X (dump I.graph U.a U.b X P) {(P.s, P.t)} := by
  have F := D.pf
  have hne : ∀ x y, x ≠ y → (prG (rule I.graph U.a U.b X P) x y).ra ≠
      (prG (rule I.graph U.a U.b X P) x y).rb := fun x y h => pp_ne F h
  have hroot : ∀ p, ¬ IsResented U X p → ¬ isRes P p := fun p h h' => h ((D.isRes_iff p).1 h')
  have hres : ∀ x y, Resents U X x y → P.res x y := fun x y h => by rw [D.hres]; exact h
  refine ⟨dump_alloc I.graph U.a U.b _ U.cover (rule_AB _ _ _ _ _) hne U.disjoint,
    dump_complete I.graph U.a U.b _ U.cover (rule_AB _ _ _ _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st hst
    rw [Finset.mem_singleton] at hst; subst hst; exact D.sp
  · -- clause 1
    intro p r hpr hp hr
    refine ⟨_, _, pp_AB U X P p r, ?_⟩
    unfold Holds
    rw [pcd, pcd, pp_comm U X P r p (fun e => hpr e.symm)]
    rcases pp_roots_recv (U := U) (X := X) F (hroot p hp) (hroot r hr) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨pieceR_of_ra h1 (pp_ne F hpr), pieceR_of_rb h2 (pp_ne F hpr)⟩
    · right; exact ⟨pieceR_of_rb h2 (pp_ne F hpr), pieceR_of_ra h1 (pp_ne F hpr)⟩
  · -- clause 2
    intro st hst
    rw [Finset.mem_singleton] at hst; subst hst
    refine ⟨?_, ?_, ?_⟩
    · unfold Holds
      rw [pcd, pp_comm U X P _ _ (fun e => F.st e.symm), pp_st _ _ _ _ F]
      exact (rootRule_st D).1
    · rw [pcE, Finset.inter_eq_left.2 (D.Xs_sub.trans (by rw [Eij_comm]; exact Eij_sub_E _ _ _))]
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, pc_s_t D]
      constructor
      · rintro ⟨j, hj⟩; split_ifs at hj
        · exact hj
        · simp at hj
      · intro hg; exact ⟨P.s, by rw [if_pos rfl]; exact hg⟩
    · intro p hp hps hpt
      have hp' := hroot p hp
      unfold Holds
      rw [pcd, pcd, pp_comm U X P P.s p (fun e => hps e.symm), pp_rs _ _ _ _ F hp' hps hpt]
      exact ⟨pieceR_left hps, pieceR_right hps⟩
  · -- clause 3
    intro p hp
    have hp' := hroot p hp
    refine ⟨fun q hsub => ?_, fun q hsub => ?_, fun q hq => ⟨fun hr => ?_, fun r hr hrp => ?_⟩⟩
    · by_cases hqp : q = p
      · subst hqp; rw [a_self]; exact Finset.empty_subset _
      have hpq : p ≠ q := fun e => hqp e.symm
      by_cases hq : isRes P q
      · by_cases hr : P.res p q
        · exfalso
          rw [D.hres] at hr
          exact absurd hr.2 (not_lt.2 (I.mono p _ _ hsub))
        · rw [← pieceR_left (A := U.a p q) (B := U.b p q) (w := rcv P p q) (F.rcv_ne hq hr).symm,
            ← pp_ro _ _ _ _ F hp' hq hr]
          exact pc_sub_dump' _ _ _ _ _ _
      · exact ((pp_R3 D hp' hq hpq).1 hsub).trans (pc_sub_dump' _ _ _ _ _ _)
    · by_cases hqp : q = p
      · subst hqp; left; rw [a_self]; exact Finset.empty_subset _
      have hpq : p ≠ q := fun e => hqp e.symm
      by_cases hq : isRes P q
      · by_cases hr : P.res p q
        · right
          rw [← pieceR_right (A := U.a q p) (B := U.b q p) hqp, ← pp_rk _ _ _ _ F hp' hr]
          exact pc_sub_dump' _ _ _ _ _ _
        · left
          rw [← pieceR_left (A := U.a p q) (B := U.b p q) (w := rcv P p q) (F.rcv_ne hq hr).symm,
            ← pp_ro _ _ _ _ F hp' hq hr]
          exact pc_sub_dump' _ _ _ _ _ _
      · rcases (pp_R3 D hp' hq hpq).2 hsub with h | h
        · exact Or.inl (h.trans (pc_sub_dump' _ _ _ _ _ _))
        · exact Or.inr (h.trans (pc_sub_dump' _ _ _ _ _ _))
    · have hr' := hres _ _ hr
      have hqp : q ≠ p := fun e => hp' (e ▸ ⟨p, hr'⟩)
      unfold Holds
      rw [pcd, pp_rk _ _ _ _ F hp' hr', pieceR_right hqp]
    · have hr' := hres _ _ hr
      have hq' : isRes P q := ⟨r, hr'⟩
      have hqp : q ≠ p := ne_of_root hp' hq'
      unfold Holds
      rw [pcd]
      by_cases hpq : P.res p q
      · rw [pp_rk _ _ _ _ F hp' hpq, pieceR_right hqp]
        exact double_parent D hpq hr' hrp
      · rw [pp_ro _ _ _ _ F hp' hq' hpq, pieceR_left (F.rcv_ne hq' hpq).symm]
  · -- clause 4
    intro i j hij
    refine ⟨_, _, pp_AB U X P i j, fun l => ?_⟩
    rw [pcd]
    exact pieceR_cases (pp_ne F hij) l
  · -- unallocated goods go to roots
    intro g hg l hl hl'
    rw [dump_res D ((D.isRes_iff l).2 hl')] at hl
    exact hg (by unfold allocated; exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hl⟩)
  · -- clause 5
    intro q hq; exact dump_res D ((D.isRes_iff q).2 hq)

end T

end EFXMultigraph.DD


set_option autoImplicit false

open Classical

namespace EFXMultigraph.DD

open EFXMultigraph

variable {n m : ℕ}

section V

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m} {P : Prm n}

lemma vle_a (i j : Fin n) (B : Finset (Fin m))
    (hB : B = U.a i j ∨ B = U.b i j ∨ B = U.a j i ∨ B = U.b j i ∨ B = ∅) :
    I.v i B ≤ I.v i (U.a i j) := by
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact le_refl _
  · exact U.a_ge_b i j
  · exact (le_max_left _ _).trans (U.balanced i j).1
  · exact (le_max_right _ _).trans (U.balanced i j).1
  · exact I.mono i _ _ (Finset.empty_subset _)

lemma block (hI : I.Cancelable) (i : Fin n) (J : Finset (Fin n)) (E S T : Fin n → Finset (Fin m))
    (hS : ∀ j ∈ J, S j ⊆ E j) (hT : ∀ j ∈ J, T j ⊆ E j)
    (hE : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (E j) (E j'))
    (hle : ∀ j ∈ J, I.v i (S j) ≤ I.v i (T j)) :
    I.v i (J.biUnion S) ≤ I.v i (J.biUnion T) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    have ih' := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      (fun x hx => hT x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy h => hE x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) h)
      (fun x hx => hle x (Finset.mem_insert_of_mem hx))
    apply observation_2_1 I.toFairDivisionInstance i (hI i) _ _ _ _
      (hle j (Finset.mem_insert_self _ _)) ih'
    have h1 : S j ∪ T j ⊆ E j :=
      Finset.union_subset (hS j (Finset.mem_insert_self _ _)) (hT j (Finset.mem_insert_self _ _))
    have h2 : J.biUnion S ∪ J.biUnion T ⊆ J.biUnion E := by
      apply Finset.union_subset
      · intro g hg; rw [Finset.mem_biUnion] at hg ⊢; obtain ⟨x, hx, hg⟩ := hg
        exact ⟨x, hx, (hS x (Finset.mem_insert_of_mem hx)) hg⟩
      · intro g hg; rw [Finset.mem_biUnion] at hg ⊢; obtain ⟨x, hx, hg⟩ := hg
        exact ⟨x, hx, (hT x (Finset.mem_insert_of_mem hx)) hg⟩
    have h3 : Disjoint (E j) (J.biUnion E) := by
      rw [Finset.disjoint_biUnion_right]
      intro x hx
      exact hE j (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)
        (fun e => hj (e ▸ hx))
    exact (h3.mono h1 h2)

lemma envy_bound (hI : I.Cancelable) {i l : Fin n} (T : Fin n → Finset (Fin m))
    (Z : Finset (Fin m)) (hT : ∀ j, T j ⊆ I.graph.Eij i j) (hTZ : ∀ j, T j ⊆ Z)
    (hle : ∀ j, I.v i (pieceR (pp I.graph U.a U.b X P i j) l) ≤ I.v i (T j)) :
    I.v i (dump I.graph U.a U.b X P l) ≤ I.v i Z := by
  rw [I.supported i, pcE]
  refine le_trans (block hI i Finset.univ (fun j => I.graph.Eij i j) _ T
    (fun j _ => pc_sub' _ _ _ _ _ _) (fun j _ => hT j) ?_ (fun j _ => hle j)) ?_
  · intro j _ j' _ h; exact Eij_disj_of_ne _ i j j' h
  · apply I.mono; intro g hg; rw [Finset.mem_biUnion] at hg
    obtain ⟨j, -, hj⟩ := hg; exact hTZ j hj

lemma pc_le_a (F : PF P) (l i j : Fin n) :
    I.v i (pieceR (pp I.graph U.a U.b X P i j) l) ≤ I.v i (U.a i j) := by
  by_cases hij : i = j
  · subst hij; rw [pc_self']
    exact vle_a i i ∅ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases pieceR_cases (pp_ne (U := U) (X := X) F hij) l with h | h | h <;> rw [h]
  · exact vle_a i j ∅ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rcases pp_AB U X P i j with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> exact vle_a i j _ (by simp)
  · rcases pp_AB U X P i j with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> exact vle_a i j _ (by simp)

lemma v_empty_le (i : Fin n) (B : Finset (Fin m)) : I.v i ∅ ≤ I.v i B :=
  I.mono i _ _ (Finset.empty_subset _)

lemma a_le_of_root (D : DF U X P) {i j : Fin n} (hij : i ≠ j) (hj : ¬ isRes P j) :
    I.v i (U.a i j) ≤ I.v i (X i) := by
  by_contra h
  apply hj; refine ⟨i, ?_⟩; rw [D.hres]; exact ⟨hij, lt_of_not_ge h⟩

lemma pc_t_other (D : DF U X P) {x y : Fin n} (hx : x ≠ P.t) (hy : y ≠ P.t) :
    pieceR (pp I.graph U.a U.b X P x y) P.t = ∅ := by
  have F := D.pf
  have hts : P.t ≠ P.s := fun h => F.st h.symm
  by_cases hxy : x = y
  · subst hxy; exact pc_self' _ _ _ _ _
  have side : ∀ u w, u ≠ w → u ≠ P.t → w ≠ P.t → ¬ isRes P u → isRes P w →
      pieceR (pp I.graph U.a U.b X P u w) P.t = ∅ := by
    intro u w huw hu' hw' hu hw
    by_cases hr : P.res u w
    · rw [pp_rk _ _ _ _ F hu hr]; exact pieceR_other (Ne.symm hw') (Ne.symm hu')
    · rw [pp_ro _ _ _ _ F hu hw hr]; exact pieceR_other (Ne.symm hu') (Ne.symm (F.rcv_ne_t hw))
  by_cases hxr : isRes P x <;> by_cases hyr : isRes P y
  · by_cases hp : P.par x = P.par y
    · rcases pp_kk _ _ _ _ F hxr hyr hp with e | e <;> rw [e] <;>
      · refine pieceR_other (Ne.symm (F.par_ne_t hxr)) ?_
        split_ifs
        · exact Ne.symm F.pst
        · exact hts
    · rcases (pp_kd _ _ _ _ F hxr hyr hp).1 with e | e <;> rw [e] <;> unfold kids2 <;>
      · refine pieceR_other hts ?_
        split_ifs <;> first | exact Ne.symm (F.par_ne_t hyr) | exact Ne.symm (F.par_ne_t hxr)
  · rw [pp_comm _ _ _ _ _ hxy]; exact side y x (Ne.symm hxy) hy hx hyr hxr
  · exact side x y hxy hx hy hxr hyr
  · rcases pp_roots_recv (U := U) (X := X) F hxr hyr with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact pc_none (by rw [e1]; exact Ne.symm hx) (by rw [e2]; exact Ne.symm hy)
    · exact pc_none (by rw [e1]; exact Ne.symm hy) (by rw [e2]; exact Ne.symm hx)

/-- T1: no one envies `t` (bound part). -/
lemma t_bound (hI : I.Cancelable) (D : DF U X P) {i : Fin n} (hit : i ≠ P.t) :
    I.v i (dump I.graph U.a U.b X P P.t) ≤ I.v i (X i) := by
  have F := D.pf
  refine le_trans (envy_bound hI (fun j => if j = P.t then U.a i P.t else ∅) (U.a i P.t)
    ?_ ?_ ?_) (a_le_of_root D hit F.tnr')
  · intro j; split_ifs with h
    · rw [h]; exact a_sub _ _
    · exact Finset.empty_subset _
  · intro j; split_ifs
    · exact le_refl _
    · exact Finset.empty_subset _
  · intro j
    by_cases h : j = P.t
    · rw [if_pos h, h]; exact pc_le_a F _ _ _
    · rw [if_neg h, pc_t_other D hit h]

/-- T3: a root `i ∉ {s,t}` does not envy another root `j ≠ s`. -/
lemma rr_bound (hI : I.Cancelable) (D : DF U X P) {i j : Fin n} (hi : ¬ isRes P i)
    (hj : ¬ isRes P j) (hij : i ≠ j) (his : i ≠ P.s) (hit : i ≠ P.t) (hjs : j ≠ P.s) :
    I.v i (dump I.graph U.a U.b X P j) ≤ I.v i (X i) := by
  have F := D.pf
  refine le_trans (envy_bound hI (fun k => if k = j then U.a i j else ∅) (U.a i j)
    ?_ ?_ ?_) (a_le_of_root D hij hj)
  · intro k; split_ifs with h
    · rw [h]; exact a_sub _ _
    · exact Finset.empty_subset _
  · intro k; split_ifs
    · exact le_refl _
    · exact Finset.empty_subset _
  · intro k
    by_cases h : k = j
    · rw [if_pos h, h]; exact pc_le_a F _ _ _
    rw [if_neg h]
    suffices pieceR (pp I.graph U.a U.b X P i k) j = ∅ by rw [this]
    by_cases hki : k = i
    · subst hki; exact pc_self' _ _ _ _ _
    by_cases hk : isRes P k
    · by_cases hr : P.res i k
      · rw [pp_rk _ _ _ _ F hi hr]; exact pieceR_other (fun e => h e.symm) (fun e => hij e.symm)
      · rw [pp_ro _ _ _ _ F hi hk hr]
        refine pieceR_other (fun e => hij e.symm) ?_
        unfold rcv; rw [if_neg his, if_neg hit]; exact hjs
    · rcases pp_roots_recv (U := U) (X := X) F hi hk with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact pc_none (by rw [e1]; exact fun e => hij e.symm) (by rw [e2]; exact fun e => h e.symm)
      · exact pc_none (by rw [e1]; exact fun e => h e.symm) (by rw [e2]; exact fun e => hij e.symm)

end V

section H

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (P : Prm n)

/-- All hypotheses of the dumping phase of Lemma D.1. -/
structure DH : Prop where
  df : DF U X P
  C01 : ∀ p q, Resents U X p q → I.v q (U.b q p ∪ Aset U X q) ≤ I.v q (X q)
  C2 : ∀ p q, p ≠ P.s → p ≠ P.t → q ≠ P.s → q ≠ P.t → p ≠ q → WeakMostResents U X p q →
    I.v P.t (U.a P.t p ∪ (Bset U P.t \ I.graph.Eij P.t p)) ≤ I.v P.t (X P.t)
  C3 : ∀ r p q, Resents U X P.s r → p ≠ P.s → p ≠ P.t → q ≠ P.s → q ≠ P.t → p ≠ q →
    WeakMostResents U X p q → I.v r (U.a r p ∪ Dset U X r ∪ U.b P.t r) ≤ I.v r (X r)
  notA : ∀ k i l j, [k, i, l, j].Nodup → Resents U X k i → Resents U X l j →
    I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) → I.v i (Dset U X i ∪ U.a i l) ≤ I.v i (X i)
  qs : ∃ q, q ≠ P.s ∧ q ≠ P.t ∧ P.ps ≠ q ∧ WeakMostResents U X P.ps q
  hRd : ∀ x y, P.Rd x y ↔ I.v y (Dset U X y ∪ U.a y (P.par x)) ≤ I.v y (X y)

variable {U X P}

lemma wmr_of_res (D : DF U X P) {p y : Fin n} (hp : ¬ isRes P p) (hy : P.res p y) :
    ∃ q, P.res p q ∧ WeakMostResents U X p q := by
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ (fun j => I.v p (U.a p j))
    ⟨y, Finset.mem_univ _⟩
  have hy' : Resents U X p y := by rw [← D.hres]; exact hy
  have hlt : I.v p (X p) < I.v p (U.a p q) := lt_of_lt_of_le hy'.2 (hq y (Finset.mem_univ _))
  have hpq : p ≠ q := by
    rintro rfl; rw [a_self] at hlt; exact absurd hlt (not_lt.2 (v_empty_le _ _))
  have hr : Resents U X p q := ⟨hpq, hlt⟩
  refine ⟨q, by rw [D.hres]; exact hr, fun h => hp ((D.isRes_iff p).2 h), fun w => D.hh.2 p q w hr,
    D.hh.1.2.2.2 p q hr, fun j => hq j (Finset.mem_univ _)⟩

lemma exists_wmr (H : DH U X P) {p : Fin n} (hp : ¬ isRes P p)
    (hc : ¬ ((∀ y, ¬ P.res p y) ∧ p ≠ P.ps)) :
    ∃ q, q ≠ P.s ∧ q ≠ P.t ∧ p ≠ q ∧ WeakMostResents U X p q := by
  have F := H.df.pf
  by_cases hpps : p = P.ps
  · subst hpps; exact H.qs
  have : ∃ y, P.res p y := by
    by_contra hn; push Not at hn; exact hc ⟨hn, hpps⟩
  obtain ⟨y, hy⟩ := this
  obtain ⟨q, hq, hw⟩ := wmr_of_res H.df hp hy
  have hqr : isRes P q := ⟨p, hq⟩
  exact ⟨q, ne_of_root F.snr hqr, ne_of_root F.tnr' hqr, (ne_of_root hp hqr).symm, hw⟩

lemma mem_Dset {j i : Fin n} (hj : IsResented U X j) : U.b j i ⊆ Dset U X i := by
  intro g hg; unfold Dset; rw [Finset.mem_biUnion]
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, hg⟩

/-- T2: `t` does not envy a root `p ∉ {s, t}`. -/
lemma t_root_bound (hI : I.Cancelable) (H : DH U X P) {p : Fin n} (hp : ¬ isRes P p)
    (hps : p ≠ P.s) (hpt : p ≠ P.t) :
    I.v P.t (dump I.graph U.a U.b X P p) ≤ I.v P.t (X P.t) := by
  have D := H.df
  have F := D.pf
  have htp : P.t ≠ p := fun e => hpt e.symm
  have hts : P.t ≠ P.s := fun e => F.st e.symm
  -- the piece of `p` in `E_{t,j}` for a child `j`
  have hres_piece : ∀ j, isRes P j → pieceR (pp I.graph U.a U.b X P P.t j) p =
      if p = rcv P P.t j then U.b P.t j else ∅ := by
    intro j hj
    rw [pp_ro _ _ _ _ F F.tnr' hj (F.tnr j)]
    split_ifs with h
    · rw [h, pieceR_right (F.rcv_ne hj (F.tnr j)).symm]
    · exact pieceR_other (fun e => htp e.symm) h
  have hroot_piece : ∀ j, ¬ isRes P j → j ≠ p → pieceR (pp I.graph U.a U.b X P P.t j) p = ∅ := by
    intro j hj hjp
    rcases pp_roots_recv (U := U) (X := X) F F.tnr' hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact pc_none (by rw [e1]; exact hpt) (by rw [e2]; exact fun e => hjp e.symm)
    · exact pc_none (by rw [e1]; exact fun e => hjp e.symm) (by rw [e2]; exact hpt)
  by_cases hc : (∀ y, ¬ P.res p y) ∧ p ≠ P.ps
  · refine le_trans (envy_bound hI (fun j => if j = p then U.a P.t p else ∅) (U.a P.t p)
      ?_ ?_ ?_) (a_le_of_root D htp hp)
    · intro j; split_ifs with h
      · rw [h]; exact a_sub _ _
      · exact Finset.empty_subset _
    · intro j; split_ifs
      · exact le_refl _
      · exact Finset.empty_subset _
    · intro j
      by_cases h : j = p
      · rw [if_pos h, h]; exact pc_le_a F _ _ _
      rw [if_neg h]
      suffices pieceR (pp I.graph U.a U.b X P P.t j) p = ∅ by rw [this]
      by_cases hjt : j = P.t
      · subst hjt; exact pc_self' _ _ _ _ _
      by_cases hj : isRes P j
      · rw [hres_piece j hj, if_neg]
        unfold rcv; rw [if_neg hts, if_pos rfl]
        split_ifs
        · exact hc.2
        · intro e; rw [e] at hc; exact hc.1 j (F.hpar j hj)
      · exact hroot_piece j hj h
  · obtain ⟨q, hqs, hqt, hpq, hw⟩ := exists_wmr H hp hc
    refine le_trans (envy_bound hI
      (fun j => if j = p then U.a P.t p else if j = P.t then ∅ else U.b j P.t)
      (U.a P.t p ∪ (Bset U P.t \ I.graph.Eij P.t p)) ?_ ?_ ?_) (H.C2 p q hps hpt hqs hqt hpq hw)
    · intro j; split_ifs with h1 h2
      · rw [h1]; exact a_sub _ _
      · exact Finset.empty_subset _
      · exact b_sub' _ _
    · intro j; split_ifs with h1 h2
      · exact Finset.subset_union_left
      · exact Finset.empty_subset _
      · intro g hg
        apply Finset.mem_union_right
        rw [Finset.mem_sdiff]
        refine ⟨?_, fun hg' => ?_⟩
        · unfold Bset; rw [Finset.mem_biUnion]
          exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, hg⟩
        · exact Finset.disjoint_left.1 (Eij_disj_of_ne I.graph P.t j p h1) (b_sub' j P.t hg) hg'
    · intro j
      by_cases h1 : j = p
      · rw [if_pos h1, h1]; exact pc_le_a F _ _ _
      rw [if_neg h1]
      by_cases h2 : j = P.t
      · rw [if_pos h2, h2, pc_self']
      rw [if_neg h2]
      by_cases hj : isRes P j
      · rw [hres_piece j hj]
        split_ifs
        · exact ((U.balanced P.t j).2).trans (min_le_right _ _)
        · exact v_empty_le _ _
      · rw [hroot_piece j hj h1]; exact v_empty_le _ _

/-- Pieces of a root `p ∉ {s,t}` in the goods of a child `v` (not resented by `p`): root side. -/
lemma pc_pv_root (D : DF U X P) {v p j : Fin n} (hv : isRes P v) (hp : ¬ isRes P p)
    (hps : p ≠ P.s) (hpt : p ≠ P.t) (hpv : ¬ P.res p v) (hj : ¬ isRes P j) (hjp : j ≠ p) :
    pieceR (pp I.graph U.a U.b X P v j) p = ∅ ∨
      (pieceR (pp I.graph U.a U.b X P v j) p = U.b P.t v ∧ j = P.t ∧ P.par v = P.s ∧ p = P.ps) := by
  have F := D.pf
  have hjv : j ≠ v := ne_of_root hj hv |>.symm
  rw [pp_comm _ _ _ _ _ (Ne.symm hjv)]
  by_cases hr : P.res j v
  · left; rw [pp_rk _ _ _ _ F hj hr]
    exact pieceR_other (ne_of_root hp hv).symm (fun e => hjp e.symm)
  rw [pp_ro _ _ _ _ F hj hv hr]
  by_cases hc : p = rcv P j v
  · have hpar : P.par v ≠ p := fun e => hpv (e ▸ F.hpar v hv)
    have hrc := hc
    unfold rcv at hrc
    by_cases hjs : j = P.s
    · rw [if_pos hjs] at hrc; exact absurd hrc.symm hpar
    rw [if_neg hjs] at hrc
    by_cases hjt : j = P.t
    · rw [if_pos hjt] at hrc
      by_cases hvs : P.par v = P.s
      · rw [if_pos hvs] at hrc
        right
        refine ⟨?_, hjt, hvs, hrc⟩
        rw [hc, pieceR_right (F.rcv_ne hv hr).symm, hjt]
      · rw [if_neg hvs] at hrc; exact absurd hrc.symm hpar
    · rw [if_neg hjt] at hrc; exact absurd hrc hps
  · left; exact pieceR_other (fun e => hjp e.symm) hc

/-- Pieces of a root `p ∉ {s,t}` in the goods of a child `v` (not resented by `p`): child side. -/
lemma pc_pv_res (H : DH U X P) {v p j : Fin n} (hv : isRes P v) (hp : ¬ isRes P p)
    (hps : p ≠ P.s) (hpv : ¬ P.res p v) (hj : isRes P j) (hjv : j ≠ v) :
    pieceR (pp I.graph U.a U.b X P v j) p = ∅ ∨
      ((pieceR (pp I.graph U.a U.b X P v j) p = U.b v j ∨
          pieceR (pp I.graph U.a U.b X P v j) p = U.b j v) ∧
        ((P.par v = P.s ∧ (p = P.ps ∨ P.res p j)) ∨
          (P.par v ≠ P.s ∧ I.v v (Dset U X v ∪ U.a v p) ≤ I.v v (X v)))) := by
  have D := H.df
  have F := D.pf
  have hparv : P.par v ≠ p := fun e => hpv (e ▸ F.hpar v hv)
  by_cases hpp : P.par v = P.par j
  · set c := if P.par v = P.s then P.ps else P.s with hcdef
    have hc_ne : P.par v ≠ c := by
      rw [hcdef]; split_ifs with h
      · intro e; exact F.pss (e.symm.trans h)
      · exact h
    have key : ∀ A B : Finset (Fin m), pieceR ⟨A, B, P.par v, c⟩ p = ∅ ∨
        (pieceR ⟨A, B, P.par v, c⟩ p = B ∧ P.par v = P.s ∧ p = P.ps) := by
      intro A B
      by_cases h : p = c
      · right
        have hc' : P.par v = P.s ∧ p = P.ps := by
          have h2 := h; rw [hcdef] at h2; split_ifs at h2 with h'
          · exact ⟨h', h2⟩
          · exact absurd h2 hps
        refine ⟨?_, hc'⟩
        rw [h, pieceR_right hc_ne]
      · left; exact pieceR_other (fun e => hparv e.symm) h
    rcases pp_kk _ _ _ _ F hv hj hpp with e | e <;> rw [e] <;> rw [← hcdef]
    · rcases key (U.a v j) (U.b v j) with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl h1, Or.inl ⟨h2, Or.inl h3⟩⟩
    · rcases key (U.a j v) (U.b j v) with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr h1, Or.inl ⟨h2, Or.inl h3⟩⟩
  obtain ⟨hor, hvs, hjs⟩ := pp_kd I.graph U.a U.b X F hv hj hpp
  have hk2 : ∀ (A B : Finset (Fin m)) (R : Fin n), pieceR ⟨A, B, P.s, R⟩ p =
      if p = R then B else ∅ := by
    intro A B R; unfold pieceR; simp only [if_neg hps]; split_ifs <;> simp
  have hjres : Resents U X (P.par j) j := by rw [← D.hres]; exact F.hpar j hj
  have hvres : Resents U X (P.par v) v := by rw [← D.hres]; exact F.hpar v hv
  by_cases hvS : P.par v = P.s
  · rw [hvs hvS]
    unfold kids2; rw [hk2, if_pos hvS]
    split_ifs with h
    · right; refine ⟨Or.inl rfl, Or.inl ⟨hvS, Or.inr ?_⟩⟩; rw [h]; exact F.hpar j hj
    · left; rfl
  by_cases hjS : P.par j = P.s
  · rw [hjs hjS]
    unfold kids2; rw [hk2, if_pos hjS]
    rw [if_neg (fun e => hparv e.symm)]; left; rfl
  rcases hor with e | e <;> rw [e] <;> unfold kids2 <;> rw [hk2]
  · rw [if_neg hvS]
    by_cases hR : P.Rd v j
    · rw [if_pos hR, if_neg (fun e => hparv e.symm)]; left; rfl
    rw [if_neg hR]
    split_ifs with h
    · right
      refine ⟨Or.inl rfl, Or.inr ⟨hvS, ?_⟩⟩
      have hlt : I.v j (X j) < I.v j (Dset U X j ∪ U.a j (P.par v)) :=
        lt_of_not_ge (fun h' => hR ((H.hRd v j).2 h'))
      have hpv' : P.par v ≠ v := hvres.1
      have hpj' : P.par j ≠ j := hjres.1
      have h1 : P.par v ≠ j := ne_of_root (F.par_root hv) hj |>.symm
      have h2 : v ≠ P.par j := ne_of_root (F.par_root hj) hv
      have hnd : [P.par v, v, P.par j, j].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
          not_or]
        exact ⟨⟨hpv', hpp, h1⟩, ⟨h2, Ne.symm hjv⟩, hpj', by simp⟩
      rw [h]; exact H.notA _ _ _ _ hnd hvres hjres hlt
    · left; rfl
  · rw [if_neg hjS]
    by_cases hR : P.Rd j v
    · rw [if_pos hR]
      split_ifs with h
      · right
        refine ⟨Or.inr rfl, Or.inr ⟨hvS, ?_⟩⟩
        rw [h]; exact (H.hRd j v).1 hR
      · left; rfl
    · rw [if_neg hR, if_neg (fun e => hparv e.symm)]; left; rfl

/-- T4: a child `v` does not envy a root `p ∉ {s,t}` that does not resent her. -/
lemma res_root_bound (hI : I.Cancelable) (H : DH U X P) {v p : Fin n} (hv : isRes P v)
    (hp : ¬ isRes P p) (hps : p ≠ P.s) (hpt : p ≠ P.t) (hpv : ¬ P.res p v) :
    I.v v (dump I.graph U.a U.b X P p) ≤ I.v v (X v) := by
  have D := H.df
  have F := D.pf
  have hvp : v ≠ p := ne_of_root hp hv
  have hapv : pieceR (pp I.graph U.a U.b X P v p) p = U.a p v := by
    rw [pp_comm _ _ _ _ _ hvp, pp_ro _ _ _ _ F hp hv hpv, pieceR_left (F.rcv_ne hv hpv).symm]
  have hle_p : I.v v (pieceR (pp I.graph U.a U.b X P v p) p) ≤ I.v v (U.a v p) := by
    rw [hapv]; exact vle_a v p _ (Or.inr (Or.inr (Or.inl rfl)))
  have bb : ∀ j, I.v v (U.b v j) ≤ I.v v (U.b j v) :=
    fun j => ((U.balanced v j).2).trans (min_le_right _ _)
  by_cases hvs : P.par v = P.s
  · by_cases hc : (∀ y, ¬ P.res p y) ∧ p ≠ P.ps
    · refine le_trans (envy_bound hI (fun j => if j = p then U.a v p else ∅) (U.a v p)
        ?_ ?_ ?_) (a_le_of_root D hvp hp)
      · intro j; split_ifs with h
        · rw [h]; exact a_sub _ _
        · exact Finset.empty_subset _
      · intro j; split_ifs
        · exact le_refl _
        · exact Finset.empty_subset _
      · intro j
        by_cases h : j = p
        · rw [if_pos h, h]; exact hle_p
        rw [if_neg h]
        suffices pieceR (pp I.graph U.a U.b X P v j) p = ∅ by rw [this]
        by_cases hjv : j = v
        · subst hjv; exact pc_self' _ _ _ _ _
        by_cases hj : isRes P j
        · rcases pc_pv_res H hv hp hps hpv hj hjv with e | ⟨-, ⟨-, h2 | h2⟩ | ⟨h2, -⟩⟩
          · exact e
          · exact absurd h2 hc.2
          · exact absurd h2 (hc.1 j)
          · exact absurd hvs h2
        · rcases pc_pv_root D hv hp hps hpt hpv hj h with e | ⟨-, -, -, h4⟩
          · exact e
          · exact absurd h4 hc.2
    · obtain ⟨q, hqs, hqt, hpq, hw⟩ := exists_wmr H hp hc
      have hsv : Resents U X P.s v := by rw [← D.hres, ← hvs]; exact F.hpar v hv
      refine le_trans (envy_bound hI
        (fun j => if j = p then U.a v p else if j = P.t then U.b P.t v
          else if isRes P j then U.b j v else ∅)
        (U.a v p ∪ Dset U X v ∪ U.b P.t v) ?_ ?_ ?_) (H.C3 v p q hsv hps hpt hqs hqt hpq hw)
      · intro j; split_ifs with h1 h2
        · rw [h1]; exact a_sub _ _
        · rw [h2]; exact b_sub' _ _
        · exact b_sub' _ _
        · exact Finset.empty_subset _
      · intro j; split_ifs with h1 h2 h3
        · exact Finset.subset_union_left.trans Finset.subset_union_left
        · exact Finset.subset_union_right
        · exact (mem_Dset ((D.isRes_iff j).1 h3)).trans
            (Finset.subset_union_right.trans Finset.subset_union_left)
        · exact Finset.empty_subset _
      · intro j
        by_cases h1 : j = p
        · rw [if_pos h1, h1]; exact hle_p
        rw [if_neg h1]
        by_cases hjv : j = v
        · subst hjv; rw [pc_self']; split_ifs <;> exact v_empty_le _ _
        by_cases hj : isRes P j
        · have hjt : j ≠ P.t := ne_of_root F.tnr' hj
          rw [if_neg hjt, if_pos hj]
          rcases pc_pv_res H hv hp hps hpv hj hjv with e | ⟨e | e, -⟩
          · rw [e]; exact v_empty_le _ _
          · rw [e]; exact bb j
          · rw [e]
        · rcases pc_pv_root D hv hp hps hpt hpv hj h1 with e | ⟨e, h2, -, -⟩
          · rw [e]; exact v_empty_le _ _
          · rw [e, if_pos h2]
  · set G := I.v v (Dset U X v ∪ U.a v p) ≤ I.v v (X v) with hG
    have hZ : I.v v (U.a v p ∪ (if G then Dset U X v else ∅)) ≤ I.v v (X v) := by
      split_ifs with hg
      · rw [Finset.union_comm]; exact hg
      · rw [Finset.union_empty]; exact a_le_of_root D hvp hp
    refine le_trans (envy_bound hI
      (fun j => if j = p then U.a v p else if isRes P j ∧ G then U.b j v else ∅)
      (U.a v p ∪ (if G then Dset U X v else ∅)) ?_ ?_ ?_) hZ
    · intro j; split_ifs with h1 h2
      · rw [h1]; exact a_sub _ _
      · exact b_sub' _ _
      · exact Finset.empty_subset _
    · intro j
      by_cases h1 : j = p
      · rw [if_pos h1]; exact Finset.subset_union_left
      rw [if_neg h1]
      by_cases h2 : isRes P j ∧ G
      · rw [if_pos h2, if_pos h2.2]
        exact (mem_Dset ((D.isRes_iff j).1 h2.1)).trans Finset.subset_union_right
      · rw [if_neg h2]; exact Finset.empty_subset _
    · intro j
      by_cases h1 : j = p
      · rw [if_pos h1, h1]; exact hle_p
      rw [if_neg h1]
      by_cases hjv : j = v
      · subst hjv; rw [pc_self']; split_ifs <;> exact v_empty_le _ _
      by_cases hj : isRes P j
      · rcases pc_pv_res H hv hp hps hpv hj hjv with e | ⟨e, ⟨h2, -⟩ | ⟨-, hg⟩⟩
        · rw [e]; exact v_empty_le _ _
        · exact absurd h2 hvs
        · rw [if_pos ⟨hj, hg⟩]
          rcases e with e | e
          · rw [e]; exact bb j
          · rw [e]
      · rcases pc_pv_root D hv hp hps hpt hpv hj h1 with e | ⟨-, -, h3, -⟩
        · rw [e]; exact v_empty_le _ _
        · exact absurd h3 hvs

lemma noStrong {Y : Alloc n m} {i j : Fin n} (h : I.v i (Y j) ≤ I.v i (Y i)) :
    ¬ StronglyEnvies I.v Y i j := by
  rintro ⟨g, -, hlt⟩
  exact absurd (lt_of_lt_of_le hlt (I.mono _ _ _ (Finset.erase_subset _ _))) (not_lt.2 h)

theorem dump_efx (hI : I.Cancelable) (H : DH U X P) :
    IsCompleteEFX I.v (dump I.graph U.a U.b X P) := by
  have D := H.df
  have F := D.pf
  have hS := dumpStructure D
  have hprops : DumpingProperties U X :=
    ⟨D.hh, fun p q h => ⟨D.hh.1.2.2.2 p q h, H.C01 p q h⟩⟩
  obtain ⟨l1, l2, l3, l4⟩ := lemma_5_4 I hI U X _ _ hprops hS
  have l4' := l4 (P.s, P.t) (Finset.mem_singleton_self _)
  simp only at l4'
  refine ⟨hS.1, hS.2.1, fun i j hij => ?_⟩
  have hroot : ∀ x, ¬ IsResented U X x → ¬ isRes P x := fun x h h' => h ((D.isRes_iff x).1 h')
  by_cases hjr : IsResented U X j
  · exact l2 j hjr i hij
  by_cases hjs : j = P.s
  · subst hjs; exact noStrong (not_lt.1 (l4'.1 i hij))
  by_cases his : i = P.s
  · subst his; exact l4'.2 j (Ne.symm hij)
  have hj := hroot j hjr
  by_cases hjt : j = P.t
  · subst hjt; exact noStrong ((t_bound hI D hij).trans (l1 i))
  by_cases hit : i = P.t
  · subst hit; exact noStrong ((t_root_bound hI H hj hjs hjt).trans (l1 _))
  by_cases hir : IsResented U X i
  · by_cases hji : Resents U X j i
    · exact noStrong (not_lt.1 (l3 j i hji))
    · have hji' : ¬ P.res j i := by rw [D.hres]; exact hji
      exact noStrong ((res_root_bound hI H ((D.isRes_iff i).2 hir) hj hjs hjt hji').trans (l1 i))
  · exact noStrong ((rr_bound hI D (hroot i hir) hj hij his hit hjs).trans (l1 i))

end H

end EFXMultigraph.DD


set_option autoImplicit false

open Classical

namespace EFXMultigraph.DD

open EFXMultigraph

section Prog

variable {n m : ℕ}

/-- Round 1: the queries `v_k(X_k)` and `v_k(a_{k,i})`. -/
def L1 (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun k => (k, X k)) ++
    (List.finRange n).flatMap (fun k => (List.finRange n).map (fun i => (k, a k i)))

/-- The resent relation read off the answers. -/
def resW (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (k i : Fin n) : Prop :=
  k ≠ i ∧ w k (X k) < w k (a k i)

/-- A chosen resenter. -/
noncomputable def parW (res : Fin n → Fin n → Prop) (y : Fin n) : Fin n :=
  if h : ∃ k, res k y then Classical.choose h else y

/-- `D_y(X)` computed from a resent relation. -/
noncomputable def DsetW (b : Fin n → Fin n → Finset (Fin m)) (res : Fin n → Fin n → Prop)
    (y : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter (fun j => ∃ k, res k j)).biUnion (fun j => b j y)

/-- Round 2: the queries `v_y(X_y)` and `v_y(D_y(X) ∪ a_{y,z})`. -/
noncomputable def L2 (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun y => (y, X y)) ++
    (List.finRange n).flatMap (fun y => (List.finRange n).map (fun z => (y, DsetW b res y ∪ a y z)))

noncomputable def mkP (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (w1 w2 : Fin n → Finset (Fin m) → ℝ) (s t ps : Fin n) : Prm n :=
  ⟨resW a X w1, parW (resW a X w1),
    fun x y => w2 y (DsetW b (resW a X w1) y ∪ a y (parW (resW a X w1) x)) ≤ w2 y (X y), s, t, ps⟩

/-- The dumping-phase algorithm of Lemma D.1 for given `s, t, p⋆`: two rounds of value queries,
then the dumping rules. -/
noncomputable def prog (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (s t ps : Fin n) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (OracleProg.ask (L1 a X)) (fun w1 =>
    OracleProg.bind (OracleProg.ask (L2 a b X (resW a X w1))) (fun w2 =>
      OracleProg.ret (dump Γ a b X (mkP a b X w1 w2 s t ps))))

lemma L1_length (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (L1 a X).length = n + n * n := by
  simp [L1, List.length_flatMap, List.sum_replicate]

lemma L2_length (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) : (L2 a b X res).length = n + n * n := by
  simp [L2, List.length_flatMap, List.sum_replicate]

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma resW_eq : resW U.a X (OracleProg.restrictTo (L1 U.a X) I.v) = Resents U X := by
  funext k i
  have h1 : OracleProg.restrictTo (L1 U.a X) I.v k (X k) = I.v k (X k) :=
    OracleProg.restrictTo_of_mem (by simp [L1])
  have h2 : OracleProg.restrictTo (L1 U.a X) I.v k (U.a k i) = I.v k (U.a k i) :=
    OracleProg.restrictTo_of_mem (by simp [L1])
  unfold resW Resents
  rw [h1, h2]

lemma DsetW_eq (y : Fin n) : DsetW U.b (Resents U X) y = Dset U X y := by
  ext g
  simp only [DsetW, Dset, resentedSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact Iff.rfl

lemma prog_eval (s t ps : Fin n) : (prog I.graph U.a U.b X s t ps).eval I.v =
    dump I.graph U.a U.b X (mkP U.a U.b X (OracleProg.restrictTo (L1 U.a X) I.v)
      (OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v) s t ps) := by
  simp only [prog, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]
  rw [resW_eq]

lemma prog_queries (s t ps : Fin n) :
    (prog I.graph U.a U.b X s t ps).queries I.v = (n + n * n) + (n + n * n) := by
  simp only [prog, OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.queries_ret,
    OracleProg.eval_ask, L1_length, L2_length, Nat.add_zero]

end Prog

section Main

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

/-- The hypotheses of the dumping phase for given `s, t, p⋆`. -/
def Hyp (s t ps : Fin n) : Prop :=
  IsHeightOne U X ∧ IsSupportPair U X s t ∧ (∀ y, ¬ Resents U X t y) ∧ ps ≠ s ∧ ps ≠ t ∧
    (∃ q, q ≠ s ∧ q ≠ t ∧ ps ≠ q ∧ WeakMostResents U X ps q) ∧
    (∀ p q, Resents U X p q → I.v q (U.b q p ∪ Aset U X q) ≤ I.v q (X q)) ∧
    (∀ p q, p ≠ s → p ≠ t → q ≠ s → q ≠ t → p ≠ q → WeakMostResents U X p q →
      I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) ≤ I.v t (X t)) ∧
    (∀ r p q, Resents U X s r → p ≠ s → p ≠ t → q ≠ s → q ≠ t → p ≠ q →
      WeakMostResents U X p q → I.v r (U.a r p ∪ Dset U X r ∪ U.b t r) ≤ I.v r (X r)) ∧
    (∀ k i l j, [k, i, l, j].Nodup → Resents U X k i → Resents U X l j →
      I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) → I.v i (Dset U X i ∪ U.a i l) ≤ I.v i (X i))

variable {U X}

lemma hyp_DH {s t ps : Fin n} (h : Hyp U X s t ps) :
    DH U X (mkP U.a U.b X (OracleProg.restrictTo (L1 U.a X) I.v)
      (OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v) s t ps) := by
  obtain ⟨hh, hsp, htr, hpss, hpst, ⟨q, hqs, hqt, hpq, hw⟩, hC01, hC2, hC3, hA⟩ := h
  set P := mkP U.a U.b X (OracleProg.restrictTo (L1 U.a X) I.v)
      (OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v) s t ps with hP
  have hres : P.res = Resents U X := by rw [hP]; unfold mkP; simp only; exact resW_eq U X
  have hpar : P.par = parW (Resents U X) := by rw [hP]; unfold mkP; simp only; rw [resW_eq]
  have hisRes : ∀ y, isRes P y ↔ IsResented U X y := by
    intro y; unfold isRes IsResented; rw [hres]
  have hs : P.s = s := rfl
  have ht : P.t = t := rfl
  have hps : P.ps = ps := rfl
  have F : PF P := by
    refine ⟨hsp.1, hpss, hpst, fun x h => ?_, fun y hy => ?_, fun u w h => ?_, fun y h => ?_,
      fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hres] at h; exact h.1 rfl
    · rw [hisRes] at hy
      have hy' : ∃ k, Resents U X k y := hy
      rw [hres, hpar]; unfold parW; rw [dif_pos hy']; exact Classical.choose_spec hy'
    · rw [hres] at h; rw [hisRes]; rintro ⟨k, hk⟩; exact hh.2 k u w hk h
    · rw [hres] at h; exact htr y h
    · rw [hisRes] at h; exact hsp.2.1 h
    · rw [hisRes] at h; exact hsp.2.2.1 h
    · rw [hisRes] at h; exact hw.1 h
  refine ⟨⟨hres, F, hh, hsp⟩, hC01, hC2, hC3, hA, ⟨q, hqs, hqt, hpq, hw⟩, fun x y => ?_⟩
  have e1 : OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v y (X y) = I.v y (X y) :=
    OracleProg.restrictTo_of_mem (by simp [L2])
  have e2 : OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v y
      (DsetW U.b (Resents U X) y ∪ U.a y (parW (Resents U X) x)) =
      I.v y (DsetW U.b (Resents U X) y ∪ U.a y (parW (Resents U X) x)) :=
    OracleProg.restrictTo_of_mem (by simp [L2])
  rw [hP]; unfold mkP; simp only; rw [resW_eq, e1, e2, DsetW_eq]

end Main

theorem main :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t : Fin n, IsSupportPair U X s t ∧
        (∀ x, x ≠ t → HoldsExactlyOneUnit U X x) ∧ (∀ y, ¬ Resents U X t y) ∧
        (∀ B, U.IsUnit B → I.v t B ≤ I.v t (U.a t s)) ∧
        (∃ p' q' : Fin n, p' ≠ s ∧ p' ≠ t ∧ q' ≠ s ∧ q' ≠ t ∧ p' ≠ q' ∧
          WeakMostResents U X p' q') ∧
        (∀ p q, Resents U X p q → I.v q (U.b q p ∪ Aset U X q) ≤ I.v q (X q)) ∧
        (∀ p q, p ≠ s → p ≠ t → q ≠ s → q ≠ t → p ≠ q → WeakMostResents U X p q →
          I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) ≤ I.v t (X t)) ∧
        (∀ r p q, Resents U X s r → p ≠ s → p ≠ t → q ≠ s → q ≠ t → p ≠ q →
          WeakMostResents U X p q → I.v r (U.a r p ∪ Dset U X r ∪ U.b t r) ≤ I.v r (X r)) ∧
        (∀ k i l j, [k, i, l, j].Nodup → Resents U X k i → Resents U X l j →
          I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) →
          I.v i (Dset U X i ∪ U.a i l) ≤ I.v i (X i)) := by
  have h4 : PolyTimeEFXFrom4 (fun n m I U X s t ps _ => Hyp U X s t ps) := by
    refine ⟨fun n m Γ a b X s t ps _ => prog Γ a b X s t ps,
      Polynomial.X + Polynomial.X ^ 2 + (Polynomial.X + Polynomial.X ^ 2),
      fun n m I U X s t ps _ hI hH => ⟨?_, ?_⟩⟩
    · rw [prog_eval]; exact dump_efx hI (hyp_DH hH)
    · rw [prog_queries]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
      have h1 : n ≤ n + m := Nat.le_add_right n m
      have h2 : n * n ≤ (n + m) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
      omega
  refine (PolyTimeEFXFrom4.exists h4).mono ?_
  rintro n m I U X - ⟨hh, s, t, hsp, -, htr, -, ⟨p', q', h1, h2, h3, h4, h5, hw⟩, hC01, hC2, hC3,
    hA⟩
  exact ⟨s, t, p', s, hh, hsp, htr, h1, h2, ⟨q', h3, h4, h5, hw⟩, hC01, hC2, hC3, hA⟩

end EFXMultigraph.DD

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t : Fin n, IsSupportPair U X s t ∧
        (∀ x, x ≠ t → HoldsExactlyOneUnit U X x) ∧ (∀ y, ¬ Resents U X t y) ∧
        (∀ B, U.IsUnit B → I.v t B ≤ I.v t (U.a t s)) ∧
        (∃ p' q' : Fin n, p' ≠ s ∧ p' ≠ t ∧ q' ≠ s ∧ q' ≠ t ∧ p' ≠ q' ∧
          WeakMostResents U X p' q') ∧
        (∀ p q, Resents U X p q → I.v q (U.b q p ∪ Aset U X q) ≤ I.v q (X q)) ∧
        (∀ p q, p ≠ s → p ≠ t → q ≠ s → q ≠ t → p ≠ q → WeakMostResents U X p q →
          I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) ≤ I.v t (X t)) ∧
        (∀ r p q, Resents U X s r → p ≠ s → p ≠ t → q ≠ s → q ≠ t → p ≠ q →
          WeakMostResents U X p q → I.v r (U.a r p ∪ Dset U X r ∪ U.b t r) ≤ I.v r (X r)) ∧
        (∀ k i l j, [k, i, l, j].Nodup → Resents U X k i → Resents U X l j →
          I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) →
          I.v i (Dset U X i ∪ U.a i l) ≤ I.v i (X i)) :=
  EFXMultigraph.DD.main
