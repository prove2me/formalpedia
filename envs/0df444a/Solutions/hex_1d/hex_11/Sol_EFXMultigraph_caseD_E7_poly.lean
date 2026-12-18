-- Prove2me | solution 1 for EFXMultigraph.caseD_E7_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:16:08.370393+00:00
-- url     : https://prove2.me/submissions/96a82898-4f56-4891-96fc-03c6fdcadfc6

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_c1.hex_7c.Thm_EFXMultigraph_lemma_5_4


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}


/-- The decision for one pair of agents: bundle `A` goes to `ra`, bundle `B` to `rb`. -/
structure PA (n m : ℕ) where
  A : Finset (Fin m)
  B : Finset (Fin m)
  ra : Fin n
  rb : Fin n

def isRes (res : Fin n → Fin n → Prop) (u : Fin n) : Prop := ∃ k, res k u

/-- Who receives `b_{x,h}` when the non-resented `x ≠ t` dumps on a child `h` of `t`
(rules (iii), (iv) of Lemma E.7). -/
noncomputable def rcv (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (t s x : Fin n) : Fin n :=
  if x = s ∨ X x ∩ Γ.Eij x t = a x t then t else s

/-- The dumping rules of Lemma 8.2 for the ordered pair `(x, y)`. -/
noncomputable def rule (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) (t s : Fin n) (x y : Fin n) : PA n m :=
  if ¬ isRes res x ∧ ¬ isRes res y then
    if X x ∩ Γ.Eij x y = a x y then ⟨a x y, b x y, x, y⟩
    else if X x ∩ Γ.Eij x y = b y x then ⟨a y x, b y x, y, x⟩
    else if X y ∩ Γ.Eij x y = a y x then ⟨a y x, b y x, y, x⟩
    else ⟨a x y, b x y, x, y⟩
  else if ¬ isRes res x then
    if res x y then ⟨a y x, b y x, y, x⟩ else ⟨a x y, b x y, x, rcv Γ a X t s x⟩
  else if ¬ isRes res y then
    if res y x then ⟨a x y, b x y, x, y⟩ else ⟨a y x, b y x, y, rcv Γ a X t s y⟩
  else ⟨a x y, b x y, t, s⟩

noncomputable def pr (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) (t s : Fin n) (x y : Fin n) : PA n m :=
  if x < y then rule Γ a b X res t s x y else rule Γ a b X res t s y x

noncomputable def piece (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) (t s : Fin n) (l x y : Fin n) : Finset (Fin m) :=
  (if l = (pr Γ a b X res t s x y).ra then (pr Γ a b X res t s x y).A else ∅) ∪
    (if l = (pr Γ a b X res t s x y).rb then (pr Γ a b X res t s x y).B else ∅)

/-- The allocation after the dumping phase. -/
noncomputable def dump (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) (t s : Fin n) : Alloc n m := fun l =>
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun xy => xy.1 < xy.2)).biUnion
    (fun xy => piece Γ a b X res t s l xy.1 xy.2)

section Generic

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res : Fin n → Fin n → Prop) (t s : Fin n)

lemma pr_comm (x y : Fin n) (h : x ≠ y) : pr Γ a b X res t s x y = pr Γ a b X res t s y x := by
  unfold pr
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · simp [hxy, not_lt.2 hxy.le]
  · exact absurd hxy h
  · simp [hxy, not_lt.2 hxy.le]

lemma piece_comm (l x y : Fin n) (h : x ≠ y) :
    piece Γ a b X res t s l x y = piece Γ a b X res t s l y x := by
  unfold piece; rw [pr_comm Γ a b X res t s x y h]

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

end Generic


section Shapes

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res : Fin n → Fin n → Prop) (t s : Fin n)

lemma pr_eq_or (x y : Fin n) :
    pr Γ a b X res t s x y = rule Γ a b X res t s x y ∨ pr Γ a b X res t s x y = rule Γ a b X res t s y x := by
  unfold pr; split_ifs <;> simp

lemma piece_of {x y : Fin n} {r : PA n m} (h : pr Γ a b X res t s x y = r) (l : Fin n) :
    piece Γ a b X res t s l x y = (if l = r.ra then r.A else ∅) ∪ (if l = r.rb then r.B else ∅) := by
  unfold piece; rw [h]

/-- rule (i): root `x` resents `y`. -/
lemma pr_root_kid {x y : Fin n} (hx : ¬ isRes res x) (hy : isRes res y) (hxy : res x y) :
    pr Γ a b X res t s x y = ⟨a y x, b y x, y, x⟩ := by
  rcases pr_eq_or Γ a b X res t s x y with h | h <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy]
  · simp [hx, hy, hxy]

/-- rule (iv): root `x`, resented `y` not resented by `x`. -/
lemma pr_root_other {x y : Fin n} (hx : ¬ isRes res x) (hy : isRes res y) (hxy : ¬ res x y) :
    pr Γ a b X res t s x y = ⟨a x y, b x y, x, rcv Γ a X t s x⟩ := by
  rcases pr_eq_or Γ a b X res t s x y with h | h <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy]
  · simp [hx, hy, hxy]

/-- rule (v): two children. -/
lemma pr_kids {x y : Fin n} (hx : isRes res x) (hy : isRes res y) :
    pr Γ a b X res t s x y = ⟨a x y, b x y, t, s⟩ ∨
    pr Γ a b X res t s x y = ⟨a y x, b y x, t, s⟩ := by
  rcases pr_eq_or Γ a b X res t s x y with h | h <;> rw [h] <;> unfold rule
  · left; simp [hx, hy]
  · right; simp [hx, hy]

/-- rule (i): two roots. -/
lemma pr_roots {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) :
    pr Γ a b X res t s x y = rule Γ a b X res t s x y ∨ pr Γ a b X res t s x y = rule Γ a b X res t s y x :=
  pr_eq_or Γ a b X res t s x y

lemma rule_roots {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) :
    rule Γ a b X res t s x y =
      if X x ∩ Γ.Eij x y = a x y then ⟨a x y, b x y, x, y⟩
      else if X x ∩ Γ.Eij x y = b y x then ⟨a y x, b y x, y, x⟩
      else if X y ∩ Γ.Eij x y = a y x then ⟨a y x, b y x, y, x⟩
      else ⟨a x y, b x y, x, y⟩ := by
  unfold rule; simp [hx, hy]

end Shapes




def pieceR (r : PA n m) (l : Fin n) : Finset (Fin m) :=
  (if l = r.ra then r.A else ∅) ∪ (if l = r.rb then r.B else ∅)

lemma pieceR_left {A B : Finset (Fin m)} {u w : Fin n} (h : u ≠ w) :
    pieceR ⟨A, B, u, w⟩ u = A := by simp [pieceR, h]

lemma pieceR_right {A B : Finset (Fin m)} {u w : Fin n} (h : u ≠ w) :
    pieceR ⟨A, B, u, w⟩ w = B := by simp [pieceR, h.symm]

lemma pieceR_other {A B : Finset (Fin m)} {u w l : Fin n} (hu : l ≠ u) (hw : l ≠ w) :
    pieceR ⟨A, B, u, w⟩ l = ∅ := by simp [pieceR, hu, hw]

section S

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res : Fin n → Fin n → Prop) (t s : Fin n)

lemma piece_eq (l x y : Fin n) : piece Γ a b X res t s l x y = pieceR (pr Γ a b X res t s x y) l := rfl

lemma rule_AB (x y : Fin n) :
    ((rule Γ a b X res t s x y).A = a x y ∧ (rule Γ a b X res t s x y).B = b x y) ∨
    ((rule Γ a b X res t s x y).A = a y x ∧ (rule Γ a b X res t s x y).B = b y x) := by
  unfold rule; split_ifs <;> simp

lemma pr_AB (x y : Fin n) :
    ((pr Γ a b X res t s x y).A = a x y ∧ (pr Γ a b X res t s x y).B = b x y) ∨
    ((pr Γ a b X res t s x y).A = a y x ∧ (pr Γ a b X res t s x y).B = b y x) := by
  rcases pr_eq_or Γ a b X res t s x y with h | h <;> rw [h]
  · exact rule_AB Γ a b X res t s x y
  · exact (rule_AB Γ a b X res t s y x).symm

/-- roots: the pair goes to `x` and `y`. -/
lemma S1_recv {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxy : x ≠ y) :
    ((pr Γ a b X res t s x y).ra = x ∧ (pr Γ a b X res t s x y).rb = y) ∨
    ((pr Γ a b X res t s x y).ra = y ∧ (pr Γ a b X res t s x y).rb = x) := by
  rcases pr_roots Γ a b X res t s hx hy with h | h <;> rw [h]
  · rw [rule_roots Γ a b X res t s hx hy]; split_ifs <;> simp
  · rw [rule_roots Γ a b X res t s hy hx]; split_ifs <;> simp

lemma rule_keep {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxy : x ≠ y)
    (hunit : ∀ i j, i ≠ j → X i ∩ Γ.Eij i j = a i j ∨ X i ∩ Γ.Eij i j = b j i ∨
      X i ∩ Γ.Eij i j = ∅)
    (hdis : Disjoint (X x) (X y)) (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) :
    X x ∩ Γ.Eij x y ⊆ pieceR (rule Γ a b X res t s x y) x ∧
    X y ∩ Γ.Eij x y ⊆ pieceR (rule Γ a b X res t s x y) y := by
  have hyx : y ≠ x := fun e => hxy e.symm
  have hE : Γ.Eij y x = Γ.Eij x y := Eij_comm Γ y x
  have cx : ∀ g, g ∈ X x → g ∈ X y → False := fun g h1 h2 =>
    Finset.disjoint_left.1 hdis h1 h2
  rw [rule_roots Γ a b X res t s hx hy]
  split_ifs with h1 h2 h3
  · rw [pieceR_left hxy, pieceR_right hxy]
    refine ⟨h1.le, ?_⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ a x y ∪ b x y := by rw [hcov]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · rw [← h1] at h; exact (cx g (Finset.mem_inter.1 h).1 hg.1).elim
    · exact h
  · rw [pieceR_left hyx, pieceR_right hyx]
    refine ⟨h2.le, ?_⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ a y x ∪ b y x := by rw [hcov, hE]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · exact h
    · rw [← h2] at h; exact (cx g (Finset.mem_inter.1 h).1 hg.1).elim
  · rw [pieceR_left hyx, pieceR_right hyx]
    refine ⟨?_, h3.le⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ a y x ∪ b y x := by rw [hcov, hE]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · rw [← h3] at h; exact (cx g hg.1 (Finset.mem_inter.1 h).1).elim
    · exact h
  · rw [pieceR_left hxy, pieceR_right hxy]
    constructor
    · rcases hunit x y hxy with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · rw [h]; exact Finset.empty_subset _
    · rcases hunit y x hyx with h | h | h
      · rw [hE] at h; exact absurd h h3
      · rw [hE] at h; rw [h]
      · rw [hE] at h; rw [h]; exact Finset.empty_subset _

lemma S1_keep {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxy : x ≠ y)
    (hunit : ∀ i j, i ≠ j → X i ∩ Γ.Eij i j = a i j ∨ X i ∩ Γ.Eij i j = b j i ∨
      X i ∩ Γ.Eij i j = ∅)
    (hdis : Disjoint (X x) (X y)) (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) :
    X x ∩ Γ.Eij x y ⊆ piece Γ a b X res t s x x y := by
  rw [piece_eq]
  rcases pr_eq_or Γ a b X res t s x y with h | h <;> rw [h]
  · exact (rule_keep Γ a b X res t s hx hy hxy hunit hdis hcov).1
  · rw [Eij_comm Γ x y]
    exact (rule_keep Γ a b X res t s hy hx (fun e => hxy e.symm) hunit hdis.symm hcov).2

/-- root `x` resents `y`. -/
lemma S2 {x y : Fin n} (hx : ¬ isRes res x) (hxy : res x y) :
    piece Γ a b X res t s y x y = a y x ∧ piece Γ a b X res t s x x y = b y x ∧
      ∀ l, l ≠ x → l ≠ y → piece Γ a b X res t s l x y = ∅ := by
  have hy : isRes res y := ⟨x, hxy⟩
  have hne : y ≠ x := fun e => hx (e ▸ hy)
  simp only [piece_eq, pr_root_kid Γ a b X res t s hx hy hxy]
  exact ⟨pieceR_left hne, pieceR_right hne, fun l h1 h2 => pieceR_other h2 h1⟩

/-- root `x`, `y` resented by another agent. -/
lemma S3 {x y : Fin n} (hx : ¬ isRes res x) (hy : isRes res y) (hxy : ¬ res x y)
    (hne : x ≠ rcv Γ a X t s x) :
    piece Γ a b X res t s x x y = a x y ∧ piece Γ a b X res t s (rcv Γ a X t s x) x y = b x y ∧
      ∀ l, l ≠ x → l ≠ rcv Γ a X t s x → piece Γ a b X res t s l x y = ∅ := by
  simp only [piece_eq, pr_root_other Γ a b X res t s hx hy hxy]
  exact ⟨pieceR_left hne, pieceR_right hne, fun l h1 h2 => pieceR_other h1 h2⟩

/-- two children. -/
lemma S4 {x y : Fin n} (hx : isRes res x) (hy : isRes res y) (hts : t ≠ s) :
    ((piece Γ a b X res t s t x y = a x y ∧ piece Γ a b X res t s s x y = b x y) ∨
      (piece Γ a b X res t s t x y = a y x ∧ piece Γ a b X res t s s x y = b y x)) ∧
      ∀ l, l ≠ t → l ≠ s → piece Γ a b X res t s l x y = ∅ := by
  rcases pr_kids Γ a b X res t s hx hy with h | h <;> simp only [piece_eq, h]
  · exact ⟨Or.inl ⟨pieceR_left hts, pieceR_right hts⟩, fun l h1 h2 => pieceR_other h1 h2⟩
  · exact ⟨Or.inr ⟨pieceR_left hts, pieceR_right hts⟩, fun l h1 h2 => pieceR_other h1 h2⟩

/-- the two receivers of a pair are distinct. -/
lemma pr_ne (hts : t ≠ s)
    (hrcv : ∀ x y, ¬ isRes res x → isRes res y → ¬ res x y → x ≠ rcv Γ a X t s x)
    {x y : Fin n} (hxy : x ≠ y) :
    (pr Γ a b X res t s x y).ra ≠ (pr Γ a b X res t s x y).rb := by
  have key : ∀ x y : Fin n, x ≠ y → ¬ isRes res x →
      (pr Γ a b X res t s x y).ra ≠ (pr Γ a b X res t s x y).rb := by
    intro x y hxy hx
    by_cases hy : isRes res y
    · by_cases hr : res x y
      · rw [pr_root_kid Γ a b X res t s hx hy hr]; exact fun e => hxy e.symm
      · rw [pr_root_other Γ a b X res t s hx hy hr]
        exact hrcv x y hx hy hr
    · rcases S1_recv Γ a b X res t s hx hy hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hxy
      · exact fun e => hxy e.symm
  by_cases hx : isRes res x
  · by_cases hy : isRes res y
    · rcases pr_kids Γ a b X res t s hx hy with h | h <;> rw [h] <;> exact hts
    · rw [pr_comm Γ a b X res t s x y hxy]; exact key y x (fun e => hxy e.symm) hy
  · exact key x y hxy hx

end S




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

lemma ends_rep (Γ : Multigraph n m) (g : Fin m) : ∃ x y, x ≠ y ∧ Γ.ends g = s(x, y) := by
  have : ∀ z : Sym2 (Fin n), ∃ x y, z = s(x, y) := by
    intro z
    induction z using Sym2.ind with
    | h x y => exact ⟨x, y, rfl⟩
  obtain ⟨x, y, h⟩ := this (Γ.ends g)
  refine ⟨x, y, ?_, h⟩
  intro e; subst e; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma mem_Eij (Γ : Multigraph n m) {g : Fin m} {x y : Fin n} :
    g ∈ Γ.Eij x y ↔ Γ.ends g = s(x, y) := by
  simp [Multigraph.Eij]

lemma mem_E (Γ : Multigraph n m) {g : Fin m} {x : Fin n} :
    g ∈ Γ.E x ↔ x ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_sub_E (Γ : Multigraph n m) (x y : Fin n) : Γ.Eij x y ⊆ Γ.E x := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left x y

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = (Finset.univ : Finset (Fin n)).biUnion (fun j => Γ.Eij i j) := by
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro hg; rw [mem_E] at hg
    obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.1 hg
    exact ⟨j, (mem_Eij Γ).2 hj⟩
  · rintro ⟨j, hj⟩; exact Eij_sub_E Γ i j hj

section D

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res : Fin n → Fin n → Prop) (t s : Fin n)

lemma pr_sub (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (x y : Fin n) :
    (pr Γ a b X res t s x y).A ⊆ Γ.Eij x y ∧ (pr Γ a b X res t s x y).B ⊆ Γ.Eij x y := by
  rcases pr_AB Γ a b X res t s x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
  · rw [Eij_comm Γ x y, ← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩

lemma piece_sub (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l x y : Fin n) :
    piece Γ a b X res t s l x y ⊆ Γ.Eij x y := by
  rw [piece_eq]; unfold pieceR
  obtain ⟨h1, h2⟩ := pr_sub Γ a b X res t s hcov x y
  apply Finset.union_subset
  · split_ifs
    · exact h1
    · exact Finset.empty_subset _
  · split_ifs
    · exact h2
    · exact Finset.empty_subset _

lemma piece_self (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l x : Fin n) :
    piece Γ a b X res t s l x x = ∅ := by
  have := piece_sub Γ a b X res t s hcov l x x
  rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma piece_sub_dump (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l x y : Fin n) :
    piece Γ a b X res t s l x y ⊆ dump Γ a b X res t s l := by
  intro g hg
  unfold dump
  rw [Finset.mem_biUnion]
  rcases lt_trichotomy x y with h | h | h
  · exact ⟨(x, y), by simp [h], hg⟩
  · subst h; rw [piece_self Γ a b X res t s hcov] at hg; simp at hg
  · refine ⟨(y, x), by simp [h], ?_⟩
    rw [piece_comm Γ a b X res t s l y x (ne_of_lt h)]; exact hg

lemma dump_inter_Eij (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l i j : Fin n) :
    dump Γ a b X res t s l ∩ Γ.Eij i j = piece Γ a b X res t s l i j := by
  apply Finset.Subset.antisymm
  · intro g hg
    rw [Finset.mem_inter] at hg
    obtain ⟨hd, he⟩ := hg
    unfold dump at hd
    rw [Finset.mem_biUnion] at hd
    obtain ⟨⟨x, y⟩, -, hp⟩ := hd
    have hs := piece_sub Γ a b X res t s hcov l x y hp
    rw [mem_Eij] at hs he
    rw [hs] at he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · by_cases hxy : x = y
      · subst hxy; exact hp
      · rw [piece_comm Γ a b X res t s l y x (fun e => hxy e.symm)]; exact hp
  · exact Finset.subset_inter (piece_sub_dump Γ a b X res t s hcov l i j)
      (piece_sub Γ a b X res t s hcov l i j)

lemma dump_inter_E (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l i : Fin n) :
    dump Γ a b X res t s l ∩ Γ.E i =
      (Finset.univ : Finset (Fin n)).biUnion (fun j => piece Γ a b X res t s l i j) := by
  rw [E_eq_biUnion, Finset.inter_biUnion]
  congr 1; funext j
  exact dump_inter_Eij Γ a b X res t s hcov l i j

lemma dump_alloc (hts : t ≠ s)
    (hrcv : ∀ x y, ¬ isRes res x → isRes res y → ¬ res x y → x ≠ rcv Γ a X t s x)
    (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (hdab : ∀ i j, Disjoint (a i j) (b i j)) :
    IsAllocation (dump Γ a b X res t s) := by
  intro l l' hll
  rw [Finset.disjoint_left]
  intro g h1 h2
  obtain ⟨x, y, hxy, he⟩ := ends_rep Γ g
  have hg : g ∈ Γ.Eij x y := (mem_Eij Γ).2 he
  have k1 : g ∈ piece Γ a b X res t s l x y := by
    rw [← dump_inter_Eij Γ a b X res t s hcov]; exact Finset.mem_inter.2 ⟨h1, hg⟩
  have k2 : g ∈ piece Γ a b X res t s l' x y := by
    rw [← dump_inter_Eij Γ a b X res t s hcov]; exact Finset.mem_inter.2 ⟨h2, hg⟩
  rw [piece_eq] at k1 k2
  have hAB : Disjoint (pr Γ a b X res t s x y).A (pr Γ a b X res t s x y).B := by
    rcases pr_AB Γ a b X res t s x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hdab x y
    · exact hdab y x
  exact Finset.disjoint_left.1
    (pieceR_disj (pr_ne Γ a b X res t s hts hrcv hxy) hAB hll) k1 k2

lemma dump_complete (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) :
    IsComplete (dump Γ a b X res t s) := by
  unfold IsComplete allocated
  apply Finset.eq_univ_of_forall
  intro g
  obtain ⟨x, y, -, he⟩ := ends_rep Γ g
  have hg : g ∈ Γ.Eij x y := (mem_Eij Γ).2 he
  have hAB : (pr Γ a b X res t s x y).A ∪ (pr Γ a b X res t s x y).B = Γ.Eij x y := by
    rcases pr_AB Γ a b X res t s x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hcov x y
    · rw [hcov, Eij_comm]
  rw [← hAB] at hg
  rw [Finset.mem_biUnion]
  rcases Finset.mem_union.1 hg with h | h
  · refine ⟨(pr Γ a b X res t s x y).ra, Finset.mem_univ _, piece_sub_dump Γ a b X res t s hcov _ x y ?_⟩
    rw [piece_eq]; unfold pieceR; simp [h]
  · refine ⟨(pr Γ a b X res t s x y).rb, Finset.mem_univ _, piece_sub_dump Γ a b X res t s hcov _ x y ?_⟩
    rw [piece_eq]; unfold pieceR; simp [h]

end D



end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}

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

lemma pieceR_of_ra {P : PA n m} {l : Fin n} (h : P.ra = l) (hne : P.ra ≠ P.rb) :
    pieceR P l = P.A := by rw [← h]; exact pieceR_ra hne

lemma pieceR_of_rb {P : PA n m} {l : Fin n} (h : P.rb = l) (hne : P.ra ≠ P.rb) :
    pieceR P l = P.B := by rw [← h]; exact pieceR_rb hne

lemma pieceR_none' {P : PA n m} {l x y : Fin n} (h1 : P.ra = x) (h2 : P.rb = y) (hx : l ≠ x)
    (hy : l ≠ y) : pieceR P l = ∅ :=
  pieceR_none (by rw [h1]; exact hx) (by rw [h2]; exact hy)

lemma ne_of_root {res : Fin n → Fin n → Prop} {r q : Fin n} (hr : ¬ isRes res r)
    (hq : isRes res q) : q ≠ r := fun e => hr (e ▸ hq)

section R

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (t s : Fin n)

/-- The structural facts about the allocation of Lemma E.7 used by the dumping phase. -/
structure EFacts : Prop where
  basic : IsBasic U X
  hh : ∀ u w z, Resents U X u w → ¬ Resents U X w z
  tres : ∀ x y, Resents U X x y → x = t
  tnr : ¬ IsResented U X t
  snr : ¬ IsResented U X s
  st : s ≠ t

variable {U X t s}

lemma EFacts.unit (F : EFacts U X t s) : ∀ i j, i ≠ j → X i ∩ I.graph.Eij i j = U.a i j ∨
    X i ∩ I.graph.Eij i j = U.b j i ∨ X i ∩ I.graph.Eij i j = ∅ := by
  intro i j hij
  exact (F.basic.2.1 i).1 j (fun e => hij e.symm)

lemma EFacts.alloc (F : EFacts U X t s) : IsAllocation X := F.basic.1.1

lemma EFacts.kid (F : EFacts U X t s) {q : Fin n} (hq : isRes (Resents U X) q) :
    Resents U X t q := by
  obtain ⟨k, hk⟩ := hq; rw [← F.tres k q hk]; exact hk

lemma EFacts.root (F : EFacts U X t s) {p q : Fin n} (h : Resents U X p q) :
    ¬ isRes (Resents U X) p := by
  rw [F.tres p q h]; exact F.tnr

lemma rcv_cases (x : Fin n) : rcv I.graph U.a X t s x = t ∨ rcv I.graph U.a X t s x = s := by
  unfold rcv; split_ifs <;> simp

lemma EFacts.rcv_nr (F : EFacts U X t s) (x : Fin n) :
    ¬ isRes (Resents U X) (rcv I.graph U.a X t s x) := by
  rcases rcv_cases (U := U) (X := X) (t := t) (s := s) x with h | h <;> rw [h]
  · exact F.tnr
  · exact F.snr

lemma EFacts.rcv_ne (F : EFacts U X t s) (x y : Fin n) (hx : ¬ isRes (Resents U X) x)
    (hy : isRes (Resents U X) y) (hxy : ¬ Resents U X x y) : x ≠ rcv I.graph U.a X t s x := by
  have hxt : x ≠ t := fun e => hxy (e ▸ F.kid hy)
  unfold rcv
  split_ifs with h
  · exact hxt
  · intro e; exact h (Or.inl e)

variable (t s)

/-- What a resented agent receives, root-side case. -/
lemma piece_res_aux (F : EFacts U X t s) {q x y : Fin n} (hq : isRes (Resents U X) q)
    (hx : ¬ isRes (Resents U X) x) (hxy : x ≠ y) :
    piece I.graph U.a U.b X (Resents U X) t s q x y ⊆ U.a q t := by
  have hqx : q ≠ x := ne_of_root hx hq
  by_cases hy : isRes (Resents U X) y
  · by_cases hr : Resents U X x y
    · obtain ⟨h1, -, h3⟩ := S2 I.graph U.a U.b X (Resents U X) t s hx hr
      by_cases hqy : q = y
      · subst hqy
        rw [h1, F.tres x q hr]
      · rw [h3 q hqx hqy]; exact Finset.empty_subset _
    · obtain ⟨-, -, h3⟩ := S3 I.graph U.a U.b X (Resents U X) t s hx hy hr (F.rcv_ne x y hx hy hr)
      rw [h3 q hqx (ne_of_root (F.rcv_nr x) hq)]; exact Finset.empty_subset _
  · rw [piece_eq]
    rcases S1_recv I.graph U.a U.b X (Resents U X) t s hx hy hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [pieceR_none' h1 h2 hqx (ne_of_root hy hq)]; exact Finset.empty_subset _
    · rw [pieceR_none' h1 h2 (ne_of_root hy hq) hqx]; exact Finset.empty_subset _

lemma piece_res_sub (F : EFacts U X t s) {q : Fin n} (hq : isRes (Resents U X) q) (x y : Fin n) :
    piece I.graph U.a U.b X (Resents U X) t s q x y ⊆ U.a q t := by
  by_cases hxy : x = y
  · subst hxy; rw [piece_self _ _ _ _ _ _ _ U.cover]; exact Finset.empty_subset _
  by_cases hx : isRes (Resents U X) x
  · by_cases hy : isRes (Resents U X) y
    · obtain ⟨-, h⟩ := S4 I.graph U.a U.b X (Resents U X) t s hx hy (fun e => F.st e.symm)
      rw [h q (ne_of_root F.tnr hq) (ne_of_root F.snr hq)]
      exact Finset.empty_subset _
    · rw [piece_comm _ _ _ _ _ _ _ q x y hxy]
      exact piece_res_aux t s F hq hy (fun e => hxy e.symm)
  · exact piece_res_aux t s F hq hx hxy

lemma dump_res (F : EFacts U X t s) {q : Fin n} (hq : IsResented U X q) :
    dump I.graph U.a U.b X (Resents U X) t s q = X q := by
  have hq' : isRes (Resents U X) q := hq
  rw [F.basic.2.2.2 _ _ (F.kid hq')]
  apply Finset.Subset.antisymm
  · intro g hg
    unfold dump at hg
    rw [Finset.mem_biUnion] at hg
    obtain ⟨⟨x, y⟩, -, h⟩ := hg
    exact piece_res_sub t s F hq' x y h
  · have h := (S2 I.graph U.a U.b X (Resents U X) t s F.tnr (F.kid hq')).1
    rw [← h]; exact piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _

/-- Keep property for roots. -/
lemma keep (F : EFacts U X t s) {p q : Fin n} (hp : ¬ isRes (Resents U X) p)
    (hq : ¬ isRes (Resents U X) q) (hpq : p ≠ q) :
    X p ∩ I.graph.Eij p q ⊆ dump I.graph U.a U.b X (Resents U X) t s p :=
  (S1_keep I.graph U.a U.b X (Resents U X) t s hp hq hpq F.unit (F.alloc hpq) U.cover).trans
    (piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_left

lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_right

lemma a_self (i : Fin n) : U.a i i = ∅ := by
  have := a_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma EFacts.hrcv (F : EFacts U X t s) : ∀ x y, ¬ isRes (Resents U X) x → isRes (Resents U X) y →
    ¬ Resents U X x y → x ≠ rcv I.graph U.a X t s x := fun x y hx hy hxy => F.rcv_ne x y hx hy hxy

theorem dumpStructure (F : EFacts U X t s) :
    DumpingStructure U X (dump I.graph U.a U.b X (Resents U X) t s) ∅ := by
  set X' := dump I.graph U.a U.b X (Resents U X) t s with hX'
  have hne : ∀ x y, x ≠ y → (pr I.graph U.a U.b X (Resents U X) t s x y).ra ≠
      (pr I.graph U.a U.b X (Resents U X) t s x y).rb := fun x y h =>
    pr_ne _ _ _ _ _ _ _ (fun e => F.st e.symm) F.hrcv h
  refine ⟨dump_alloc _ _ _ _ _ _ _ (fun e => F.st e.symm) F.hrcv U.cover U.disjoint,
    dump_complete _ _ _ _ _ _ _ U.cover, by simp, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · -- clause 1
    intro p r hpr hp hr
    refine ⟨_, _, pr_AB I.graph U.a U.b X (Resents U X) t s p r, ?_⟩
    unfold Holds
    rw [hX', dump_inter_Eij _ _ _ _ _ _ _ U.cover, dump_inter_Eij _ _ _ _ _ _ _ U.cover,
      piece_comm _ _ _ _ _ _ _ r r p (fun e => hpr e.symm), piece_eq, piece_eq]
    rcases S1_recv I.graph U.a U.b X (Resents U X) t s hp hr hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨pieceR_of_ra h1 (hne p r hpr), pieceR_of_rb h2 (hne p r hpr)⟩
    · right; exact ⟨pieceR_of_rb h2 (hne p r hpr), pieceR_of_ra h1 (hne p r hpr)⟩
  · -- clause 3
    intro p hp
    have hp' : ¬ isRes (Resents U X) p := hp
    have hmain : ∀ q, q ≠ p → ¬ isRes (Resents U X) q →
        X p ∩ I.graph.Eij p q ⊆ X' p := fun q hqp hq => keep t s F hp' hq (fun e => hqp e.symm)
    refine ⟨?_, ?_, ?_⟩
    · intro q hsub
      by_cases hqp : q = p
      · subst hqp; rw [a_self]; exact Finset.empty_subset _
      by_cases hq : isRes (Resents U X) q
      · by_cases hr : Resents U X p q
        · exfalso
          have := I.mono p _ _ hsub
          exact absurd hr.2 (not_lt.2 this)
        · have := (S3 I.graph U.a U.b X (Resents U X) t s hp' hq hr (F.rcv_ne p q hp' hq hr)).1
          rw [hX', ← this]; exact piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _
      · exact (Finset.subset_inter hsub (a_sub p q)).trans (hmain q hqp hq)
    · intro q hsub
      by_cases hqp : q = p
      · subst hqp; left; rw [a_self]; exact Finset.empty_subset _
      by_cases hq : isRes (Resents U X) q
      · by_cases hr : Resents U X p q
        · right
          have := (S2 I.graph U.a U.b X (Resents U X) t s hp' hr).2.1
          rw [hX', ← this]; exact piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _
        · left
          have := (S3 I.graph U.a U.b X (Resents U X) t s hp' hq hr (F.rcv_ne p q hp' hq hr)).1
          rw [hX', ← this]; exact piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _
      · right
        have hb : U.b q p ⊆ I.graph.Eij p q := by rw [Eij_comm]; exact b_sub q p
        exact (Finset.subset_inter hsub hb).trans (hmain q hqp hq)
    · intro q hq
      have hq' : isRes (Resents U X) q := hq
      refine ⟨fun hr => ?_, fun r hr hrp => ?_⟩
      · unfold Holds
        rw [hX', dump_inter_Eij _ _ _ _ _ _ _ U.cover]
        exact (S2 I.graph U.a U.b X (Resents U X) t s hp' hr).2.1
      · have hpq : ¬ Resents U X p q := fun h => hrp (by rw [F.tres r q hr, F.tres p q h])
        unfold Holds
        rw [hX', dump_inter_Eij _ _ _ _ _ _ _ U.cover]
        exact (S3 I.graph U.a U.b X (Resents U X) t s hp' hq' hpq (F.rcv_ne p q hp' hq' hpq)).1
  · -- clause 4
    intro i j hij
    refine ⟨_, _, pr_AB I.graph U.a U.b X (Resents U X) t s i j, fun l => ?_⟩
    rw [hX', dump_inter_Eij _ _ _ _ _ _ _ U.cover, piece_eq]
    exact pieceR_cases (hne i j hij) l
  · -- unallocated goods go to roots
    intro g hg l hl hres
    rw [hX', dump_res t s F hres] at hl
    exact hg (by unfold allocated; exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hl⟩)
  · -- clause 5
    intro q hq; exact dump_res t s F hq

end R

end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}

section V

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m}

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

end V

section W

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m} (t s : Fin n)

lemma envy_bound (hI : I.Cancelable) {i p : Fin n} (T : Fin n → Finset (Fin m))
    (Z : Finset (Fin m)) (hT : ∀ j, T j ⊆ I.graph.Eij i j) (hTZ : ∀ j, T j ⊆ Z)
    (hle : ∀ j, I.v i (piece I.graph U.a U.b X (Resents U X) t s p i j) ≤ I.v i (T j)) :
    I.v i (dump I.graph U.a U.b X (Resents U X) t s p) ≤ I.v i Z := by
  rw [I.supported i, dump_inter_E _ _ _ _ _ _ _ U.cover]
  refine le_trans (block hI i Finset.univ (fun j => I.graph.Eij i j) _ T
    (fun j _ => piece_sub _ _ _ _ _ _ _ U.cover _ _ _) (fun j _ => hT j) ?_ (fun j _ => hle j)) ?_
  · intro j _ j' _ h; apply Eij_disj; intro e; exact h (Sym2.congr_right.1 e)
  · apply I.mono; intro g hg; rw [Finset.mem_biUnion] at hg
    obtain ⟨j, -, hj⟩ := hg; exact hTZ j hj

lemma piece_le_a (F : EFacts U X t s) (l i j : Fin n) :
    I.v i (piece I.graph U.a U.b X (Resents U X) t s l i j) ≤ I.v i (U.a i j) := by
  by_cases hij : i = j
  · subst hij; rw [piece_self _ _ _ _ _ _ _ U.cover]
    exact vle_a i i ∅ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rw [piece_eq]
  have hne := pr_ne I.graph U.a U.b X (Resents U X) t s (fun e => F.st e.symm) F.hrcv hij
  rcases pieceR_cases hne l with h | h | h <;> rw [h]
  · exact vle_a i j ∅ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rcases pr_AB I.graph U.a U.b X (Resents U X) t s i j with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;>
      exact vle_a i j _ (by simp)
  · rcases pr_AB I.graph U.a U.b X (Resents U X) t s i j with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;>
      exact vle_a i j _ (by simp)

/-- Pieces of a root `j` in the goods of another root `i`. -/
lemma piece_rr (F : EFacts U X t s) {i j j' : Fin n} (hi : ¬ isRes (Resents U X) i)
    (hj : ¬ isRes (Resents U X) j) (hij : i ≠ j) (hjj : j' ≠ j) :
    piece I.graph U.a U.b X (Resents U X) t s j i j' =
      if isRes (Resents U X) j' ∧ ¬ Resents U X i j' ∧ j = rcv I.graph U.a X t s i then U.b i j'
      else ∅ := by
  by_cases hj'i : j' = i
  · subst hj'i
    rw [piece_self _ _ _ _ _ _ _ U.cover, if_neg (fun h => hi h.1)]
  by_cases hj' : isRes (Resents U X) j'
  · by_cases hr : Resents U X i j'
    · rw [if_neg (fun h => h.2.1 hr)]
      exact (S2 I.graph U.a U.b X (Resents U X) t s hi hr).2.2 j (fun e => hij e.symm) hjj.symm
    · obtain ⟨-, h2, h3⟩ := S3 I.graph U.a U.b X (Resents U X) t s hi hj' hr (F.rcv_ne i j' hi hj' hr)
      by_cases hc : j = rcv I.graph U.a X t s i
      · rw [if_pos ⟨hj', hr, hc⟩, hc, h2]
      · rw [if_neg (fun h => hc h.2.2)]
        exact h3 j (fun e => hij e.symm) hc
  · rw [if_neg (fun h => hj' h.1), piece_eq]
    rcases S1_recv I.graph U.a U.b X (Resents U X) t s hi hj' (fun e => hj'i e.symm) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact pieceR_none' h1 h2 (fun e => hij e.symm) hjj.symm
    · exact pieceR_none' h1 h2 hjj.symm (fun e => hij e.symm)

/-- What `s` receives from the goods of a child `h`. -/
lemma piece_kid_s (F : EFacts U X t s) {h j' : Fin n} (hh : isRes (Resents U X) h) (hj'h : j' ≠ h)
    (hj's : j' ≠ s) :
    piece I.graph U.a U.b X (Resents U X) t s s h j' = ∅ ∨
      piece I.graph U.a U.b X (Resents U X) t s s h j' = U.b j' h ∨
      piece I.graph U.a U.b X (Resents U X) t s s h j' = U.b h j' := by
  by_cases hj' : isRes (Resents U X) j'
  · rcases (S4 I.graph U.a U.b X (Resents U X) t s hh hj' (fun e => F.st e.symm)).1 with
      ⟨-, h2⟩ | ⟨-, h2⟩
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h2)
  · rw [piece_comm _ _ _ _ _ _ _ s h j' (Ne.symm hj'h)]
    by_cases hr : Resents U X j' h
    · left
      exact (S2 I.graph U.a U.b X (Resents U X) t s hj' hr).2.2 s (Ne.symm hj's)
        (ne_of_root F.snr hh).symm
    · obtain ⟨-, h2, h3⟩ := S3 I.graph U.a U.b X (Resents U X) t s hj' hh hr (F.rcv_ne j' h hj' hh hr)
      by_cases hc : s = rcv I.graph U.a X t s j'
      · right; left; rw [← hc] at h2; exact h2
      · left; exact h3 s (Ne.symm hj's) hc

/-- A root `j ∉ {t, s}` receives nothing from the goods of a child `h` outside `E_{h,j}`. -/
lemma piece_kid_j (F : EFacts U X t s) {h j j' : Fin n} (hh : isRes (Resents U X) h)
    (hj : ¬ isRes (Resents U X) j) (hjt : j ≠ t) (hjs : j ≠ s) (hjj : j' ≠ j) :
    piece I.graph U.a U.b X (Resents U X) t s j h j' = ∅ := by
  by_cases hj'h : j' = h
  · subst hj'h; exact piece_self _ _ _ _ _ _ _ U.cover _ _
  by_cases hj' : isRes (Resents U X) j'
  · exact (S4 I.graph U.a U.b X (Resents U X) t s hh hj' (fun e => F.st e.symm)).2 j hjt hjs
  · rw [piece_comm _ _ _ _ _ _ _ j h j' (Ne.symm hj'h)]
    by_cases hr : Resents U X j' h
    · exact (S2 I.graph U.a U.b X (Resents U X) t s hj' hr).2.2 j (Ne.symm hjj)
        (ne_of_root hj hh).symm
    · obtain ⟨-, -, h3⟩ := S3 I.graph U.a U.b X (Resents U X) t s hj' hh hr (F.rcv_ne j' h hj' hh hr)
      apply h3 j (Ne.symm hjj)
      rcases rcv_cases (U := U) (X := X) (t := t) (s := s) j' with e | e <;> rw [e]
      · exact hjt
      · exact hjs

end W

section A

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

/-- The `E_{h,u}`-component of `A_h(X)` (when `X_h ∩ E_{h,u} = ∅`). -/
noncomputable def Acomp (h u : Fin n) : Finset (Fin m) :=
  if (X u ∩ I.graph.Eij h u).Nonempty then I.graph.Eij h u \ X u else U.a h u

variable {U X}

lemma Acomp_sub_E (h u : Fin n) : Acomp U X h u ⊆ I.graph.Eij h u := by
  unfold Acomp; split_ifs
  · exact Finset.sdiff_subset
  · exact a_sub h u

lemma Acomp_sub_Aset {h u : Fin n} (hu : u ≠ h) (hX : X h ∩ I.graph.Eij h u = ∅) :
    Acomp U X h u ⊆ Aset U X h := by
  unfold Acomp Aset
  split_ifs with hn
  · intro g hg
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    exact ⟨u, by simp [hu, hX, hn], hg⟩
  · intro g hg
    apply Finset.mem_union_left
    rw [Finset.mem_biUnion]
    refine ⟨u, ?_, hg⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    simp [hu, hX, hn]

lemma Acomp_bound {h u : Fin n} (hu : u ≠ h)
    (hunit : X u ∩ I.graph.Eij u h = U.a u h ∨ X u ∩ I.graph.Eij u h = U.b h u ∨
      X u ∩ I.graph.Eij u h = ∅) :
    I.v h (U.b u h) ≤ I.v h (Acomp U X h u) ∧ I.v h (U.b h u) ≤ I.v h (Acomp U X h u) := by
  have hbal := U.balanced h u
  have k1 : I.v h (U.b u h) ≤ I.v h (U.a h u) := (le_max_right _ _).trans hbal.1
  have k2 : I.v h (U.b h u) ≤ I.v h (U.a h u) := U.a_ge_b h u
  have hE : I.graph.Eij h u = I.graph.Eij u h := Eij_comm _ h u
  unfold Acomp
  split_ifs with hn
  · have hsd : I.graph.Eij h u \ X u = I.graph.Eij h u \ (X u ∩ I.graph.Eij h u) := by
      rw [Finset.inter_comm, Finset.sdiff_inter_self_left]
    rw [hsd]
    rw [hE] at hn ⊢
    rcases hunit with e | e | e
    · rw [e, ← U.cover u h, Finset.union_sdiff_cancel_left (U.disjoint u h)]
      exact ⟨le_refl _, hbal.2.trans (min_le_right _ _)⟩
    · rw [e, ← hE, ← U.cover h u, Finset.union_sdiff_cancel_right (U.disjoint h u)]
      exact ⟨k1, k2⟩
    · rw [e] at hn; simp at hn
  · exact ⟨k1, k2⟩

end A

end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}

section E

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (t s : Fin n)

/-- The hypotheses of Lemma E.7 for the agents `t` (the root) and `s`. -/
def E7Hyp : Prop :=
  IsHeightOne U X ∧ (∃ x, Resents U X t x) ∧ (∀ x y, Resents U X x y → x = t) ∧
    ¬ IsResented U X s ∧ s ≠ t ∧
    (∀ h, IsResented U X h →
      I.v h (U.b h t ∪ Aset U X h) < I.v h (X h) ∧
        I.v h (U.a h s ∪ (Aset U X h \ I.graph.Eij h s)) < I.v h (X h)) ∧
    I.v s (U.a s t ∪ Dset U X s) ≤ I.v s (X s) ∧
    (∀ i, ¬ IsResented U X i → i ≠ s → i ≠ t →
      Holds I.graph X i t (U.a i t) ∨ Holds I.graph X i s (U.a i s))

variable {U X t s}

lemma E7Hyp.facts (hE : E7Hyp U X t s) : EFacts U X t s := by
  obtain ⟨hh, ⟨x, hx⟩, htr, hs, hst, -, -, -⟩ := hE
  refine ⟨hh.1, hh.2, htr, ?_, hs, hst⟩
  rintro ⟨k, hk⟩; exact hh.2 k t x hk hx

lemma E7Hyp.props (hE : E7Hyp U X t s) : DumpingProperties U X := by
  obtain ⟨hh, -, htr, -, -, h1, -, -⟩ := hE
  refine ⟨hh, fun p q h => ⟨hh.1.2.2.2 p q h, ?_⟩⟩
  rw [htr p q h]
  exact le_of_lt (h1 q ⟨p, h⟩).1

lemma mem_Dset {j i : Fin n} (hj : IsResented U X j) : U.b j i ⊆ Dset U X i := by
  intro g hg; unfold Dset; rw [Finset.mem_biUnion]
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, hg⟩

lemma vmono_empty (i : Fin n) (B : Finset (Fin m)) : I.v i ∅ ≤ I.v i B :=
  I.mono i _ _ (Finset.empty_subset _)

/-- A resented agent `h` does not envy a root `j ∉ {s, t}`. -/
lemma noEnvy_hj (hI : I.Cancelable) (hE : E7Hyp U X t s) {h j : Fin n} (hh : IsResented U X h)
    (hj : ¬ IsResented U X j) (hjt : j ≠ t) (hjs : j ≠ s) :
    I.v h (dump I.graph U.a U.b X (Resents U X) t s j) ≤
      I.v h (dump I.graph U.a U.b X (Resents U X) t s h) := by
  have F := hE.facts
  have hh' : isRes (Resents U X) h := hh
  have hj' : ¬ isRes (Resents U X) j := hj
  have hkid : Resents U X t h := F.kid hh'
  rw [dump_res t s F hh]
  have hhj : h ≠ j := ne_of_root hj' hh'
  have hr : ¬ Resents U X j h := fun r => hjt (F.tres j h r)
  have hpj : piece I.graph U.a U.b X (Resents U X) t s j h j = U.a j h := by
    rw [piece_comm _ _ _ _ _ _ _ j h j hhj]
    exact (S3 I.graph U.a U.b X (Resents U X) t s hj' hh' hr (F.rcv_ne j h hj' hh' hr)).1
  refine le_trans (envy_bound t s hI (fun j' => if j' = j then U.a j h else ∅) (U.a j h)
    ?_ ?_ ?_) ?_
  · intro j'; split_ifs with e
    · rw [e, Eij_comm]; exact a_sub j h
    · exact Finset.empty_subset _
  · intro j'; split_ifs
    · exact le_refl _
    · exact Finset.empty_subset _
  · intro j'
    by_cases e : j' = j
    · rw [if_pos e, e, hpj]
    · rw [if_neg e, piece_kid_j t s F hh' hj' hjt hjs e]
  · refine (vle_a h j _ (Or.inr (Or.inr (Or.inl rfl)))).trans ?_
    exact le_of_not_gt fun hlt => F.hh t h j hkid ⟨hhj, hlt⟩

/-- A resented agent `h` does not envy `s`. -/
lemma noEnvy_hs (hI : I.Cancelable) (hE : E7Hyp U X t s) {h : Fin n} (hh : IsResented U X h) :
    I.v h (dump I.graph U.a U.b X (Resents U X) t s s) ≤
      I.v h (dump I.graph U.a U.b X (Resents U X) t s h) := by
  have F := hE.facts
  have hH1 := (hE.2.2.2.2.2.1 h hh).2
  have hh' : isRes (Resents U X) h := hh
  have hkid : Resents U X t h := F.kid hh'
  rw [dump_res t s F hh]
  have hXh : X h = U.a h t := F.basic.2.2.2 t h hkid
  have hht : h ≠ t := ne_of_root F.tnr hh'
  have hhs : h ≠ s := ne_of_root F.snr hh'
  refine le_trans (envy_bound t s hI (fun j' => if j' = s then U.a h s else
      if j' = t ∨ j' = h then ∅ else Acomp U X h j')
    (U.a h s ∪ (Aset U X h \ I.graph.Eij h s)) ?_ ?_ ?_) hH1.le
  · intro j'; split_ifs with e1 e2
    · rw [e1]; exact a_sub h s
    · exact Finset.empty_subset _
    · exact Acomp_sub_E h j'
  · intro j'; split_ifs with e1 e2
    · exact Finset.subset_union_left
    · exact Finset.empty_subset _
    · push Not at e2
      apply Finset.subset_union_right.trans'
      intro g hg
      rw [Finset.mem_sdiff]
      refine ⟨Acomp_sub_Aset e2.2 ?_ hg, ?_⟩
      · rw [hXh, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter] at hx
        exact Finset.disjoint_left.1 (Eij_disj I.graph h t h j'
          (fun e => e2.1 (Sym2.congr_right.1 e).symm)) (a_sub h t hx.1) hx.2
      · intro hs'
        exact Finset.disjoint_left.1 (Eij_disj I.graph h j' h s
          (fun e => e1 (Sym2.congr_right.1 e))) (Acomp_sub_E h j' hg) hs'
  · intro j'
    by_cases e1 : j' = s
    · rw [if_pos e1, e1]; exact piece_le_a t s F s h s
    rw [if_neg e1]
    by_cases e2 : j' = t ∨ j' = h
    · rw [if_pos e2]
      rcases e2 with e2 | e2
      · rw [e2, piece_comm _ _ _ _ _ _ _ s h t hht,
          (S2 I.graph U.a U.b X (Resents U X) t s F.tnr hkid).2.2 s F.st hhs.symm]
      · rw [e2, piece_self _ _ _ _ _ _ _ U.cover]
    · rw [if_neg e2]
      push Not at e2
      have hb := Acomp_bound (U := U) (X := X) e2.2 (F.unit j' h e2.2)
      rcases piece_kid_s t s F hh' e2.2 e1 with k | k | k <;> rw [k]
      · exact vmono_empty h _
      · exact hb.1
      · exact hb.2

/-- Two roots: `i` does not envy `j`. -/
lemma noEnvy_nn (hI : I.Cancelable) (hE : E7Hyp U X t s) {i j : Fin n}
    (hi : ¬ IsResented U X i) (hj : ¬ IsResented U X j) (hij : i ≠ j) :
    I.v i (dump I.graph U.a U.b X (Resents U X) t s j) ≤
      I.v i (dump I.graph U.a U.b X (Resents U X) t s i) := by
  have F := hE.facts
  have L := lemma_5_4 I hI U X _ ∅ hE.props (dumpStructure t s F)
  have hi' : ¬ isRes (Resents U X) i := hi
  have hj' : ¬ isRes (Resents U X) j := hj
  have hXij : I.v i (U.a i j) ≤ I.v i (X i) := le_of_not_gt fun hlt => hj ⟨i, hij, hlt⟩
  by_cases hc : i ≠ t ∧ j = rcv I.graph U.a X t s i
  · by_cases his : i = s
    · -- `i = s`, `j = t`
      have hjt : j = t := by rw [hc.2]; unfold rcv; rw [if_pos (Or.inl his)]
      have hH2 := hE.2.2.2.2.2.2.1
      rw [← his, ← hjt] at hH2
      refine le_trans (envy_bound t s hI (fun j' => if j' = j then U.a i j else
          if isRes (Resents U X) j' then U.b j' i else ∅) (U.a i j ∪ Dset U X i) ?_ ?_ ?_)
        (hH2.trans (L.1 i))
      · intro j'; split_ifs with e1 e2
        · rw [e1]; exact a_sub i j
        · rw [Eij_comm]; exact b_sub j' i
        · exact Finset.empty_subset _
      · intro j'; split_ifs with e1 e2
        · exact Finset.subset_union_left
        · exact (mem_Dset e2).trans Finset.subset_union_right
        · exact Finset.empty_subset _
      · intro j'
        by_cases e1 : j' = j
        · rw [if_pos e1, e1]; exact piece_le_a t s F j i j
        rw [if_neg e1, piece_rr t s F hi' hj' hij e1]
        split_ifs with e2 e3
        · exact (U.balanced i j').2.trans (min_le_right _ _)
        · exact absurd e2.1 e3
        · exact vmono_empty i _
        · exact vmono_empty i _
    · -- `i ∉ {s, t}`: `X_i ∩ E_{i,j} = a_{i,j}`
      have hHold : X i ∩ I.graph.Eij i j = U.a i j := by
        rw [hc.2]
        unfold rcv
        by_cases hX : X i ∩ I.graph.Eij i t = U.a i t
        · rw [if_pos (Or.inr hX)]; exact hX
        · rw [if_neg (fun h => h.elim his hX)]
          rcases hE.2.2.2.2.2.2.2 i hi his hc.1 with h | h
          · exact absurd h hX
          · exact h
      have hkeep : U.a i j ⊆ dump I.graph U.a U.b X (Resents U X) t s i := by
        rw [← hHold]; exact keep t s F hi' hj' hij
      have hpb : piece I.graph U.a U.b X (Resents U X) t s j i j ⊆ U.b i j := by
        intro g hg
        have hgE := piece_sub _ _ _ _ _ _ _ U.cover _ _ _ hg
        have hgj := piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _ hg
        rw [← U.cover] at hgE
        rcases Finset.mem_union.1 hgE with h | h
        · exact absurd (hkeep h) (Finset.disjoint_right.1
            ((dumpStructure t s F).1 hij) hgj)
        · exact h
      refine envy_bound t s hI (fun j' => if j' = j then U.a i j else
          if isRes (Resents U X) j' then U.a i j' else ∅) _ ?_ ?_ ?_
      · intro j'; split_ifs with e1 e2
        · rw [e1]; exact a_sub i j
        · exact a_sub i j'
        · exact Finset.empty_subset _
      · intro j'; split_ifs with e1 e2
        · exact hkeep
        · have hr : ¬ Resents U X i j' := fun r => hc.1 (F.tres i j' r)
          rw [← (S3 I.graph U.a U.b X (Resents U X) t s hi' e2 hr (F.rcv_ne i j' hi' e2 hr)).1]
          exact piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _
        · exact Finset.empty_subset _
      · intro j'
        by_cases e1 : j' = j
        · rw [if_pos e1, e1]
          exact (I.mono i _ _ hpb).trans (U.a_ge_b i j)
        rw [if_neg e1, piece_rr t s F hi' hj' hij e1]
        split_ifs with e2 e3
        · exact U.a_ge_b i j'
        · exact absurd e2.1 e3
        · exact vmono_empty i _
        · exact vmono_empty i _
  · refine le_trans (envy_bound t s hI (fun j' => if j' = j then U.a i j else ∅) (U.a i j)
      ?_ ?_ ?_) (hXij.trans (L.1 i))
    · intro j'; split_ifs with e
      · rw [e]; exact a_sub i j
      · exact Finset.empty_subset _
    · intro j'; split_ifs
      · exact le_refl _
      · exact Finset.empty_subset _
    · intro j'
      by_cases e1 : j' = j
      · rw [if_pos e1, e1]; exact piece_le_a t s F j i j
      rw [if_neg e1, piece_rr t s F hi' hj' hij e1, if_neg]
      rintro ⟨e2, e3, e4⟩
      exact hc ⟨fun e => e3 (e ▸ F.kid e2), e4⟩

theorem dump_efx (hI : I.Cancelable) (hE : E7Hyp U X t s) :
    IsCompleteEFX I.v (dump I.graph U.a U.b X (Resents U X) t s) := by
  have F := hE.facts
  have DS := dumpStructure t s F
  have L := lemma_5_4 I hI U X _ ∅ hE.props DS
  refine ⟨DS.1, DS.2.1, fun i j hij => ?_⟩
  by_cases hj : IsResented U X j
  · exact L.2.1 j hj i hij
  have hle : I.v i (dump I.graph U.a U.b X (Resents U X) t s j) ≤
      I.v i (dump I.graph U.a U.b X (Resents U X) t s i) := by
    by_cases hi : IsResented U X i
    · by_cases hjt : j = t
      · have := L.2.2.1 t i (F.kid hi)
        rw [hjt]; unfold Envies at this; exact le_of_not_gt this
      by_cases hjs : j = s
      · rw [hjs]; exact noEnvy_hs hI hE hi
      · exact noEnvy_hj hI hE hi hj hjt hjs
    · exact noEnvy_nn hI hE hi hj hij
  rintro ⟨g, -, hlt⟩
  exact absurd hlt (not_lt.2 ((I.mono i _ _ (Finset.erase_subset g _)).trans hle))

end E

end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

section Prog

variable {n m : ℕ}

/-- The queries `v_k(X_k)` and `v_k(a_{k,i})` for all agents. -/
def L1 (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun k => (k, X k)) ++
    (List.finRange n).flatMap (fun k => (List.finRange n).map (fun i => (k, a k i)))

/-- The resent relation read off the answers. -/
def resW (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (k i : Fin n) : Prop :=
  k ≠ i ∧ w k (X k) < w k (a k i)

/-- The algorithm of Lemma E.7 for given `t, s`: one round of value queries, then the dumping
phase. -/
noncomputable def prog (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (t s : Fin n) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (OracleProg.ask (L1 a X)) (fun w1 =>
    OracleProg.ret (dump Γ a b X (resW a X w1) t s))

lemma L1_length (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (L1 a X).length = n + n * n := by
  simp [L1, List.length_flatMap, List.sum_replicate]

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma resW_eq : resW U.a X (OracleProg.restrictTo (L1 U.a X) I.v) = Resents U X := by
  funext k i
  have h1 : OracleProg.restrictTo (L1 U.a X) I.v k (X k) = I.v k (X k) :=
    OracleProg.restrictTo_of_mem (by simp [L1])
  have h2 : OracleProg.restrictTo (L1 U.a X) I.v k (U.a k i) = I.v k (U.a k i) :=
    OracleProg.restrictTo_of_mem (by simp [L1])
  unfold resW Resents
  rw [h1, h2]

lemma prog_eval (t s : Fin n) : (prog I.graph U.a U.b X t s).eval I.v =
    dump I.graph U.a U.b X (Resents U X) t s := by
  simp only [prog, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]
  rw [resW_eq]

lemma prog_queries (t s : Fin n) : (prog I.graph U.a U.b X t s).queries I.v = n + n * n := by
  simp only [prog, OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.queries_ret,
    OracleProg.eval_ask, L1_length]
  ring

end Prog

theorem main :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ t s : Fin n, (∃ x, Resents U X t x) ∧ (∀ x y, Resents U X x y → x = t) ∧
        ¬ IsResented U X s ∧ s ≠ t ∧
        (∀ h, IsResented U X h →
          I.v h (U.b h t ∪ Aset U X h) < I.v h (X h) ∧
            I.v h (U.a h s ∪ (Aset U X h \ I.graph.Eij h s)) < I.v h (X h)) ∧
        I.v s (U.a s t ∪ Dset U X s) ≤ I.v s (X s) ∧
        (∀ i, ¬ IsResented U X i → i ≠ s → i ≠ t →
          Holds I.graph X i t (U.a i t) ∨ Holds I.graph X i s (U.a i s)) := by
  have h4 : PolyTimeEFXFrom4 (fun n m I U X t s _ _ => E7Hyp U X t s) := by
    refine ⟨fun n m Γ a b X t s _ _ => prog Γ a b X t s, Polynomial.X + Polynomial.X ^ 2,
      fun n m I U X t s _ _ hI hE => ⟨?_, ?_⟩⟩
    · rw [prog_eval]; exact dump_efx hI hE
    · rw [prog_queries]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
      have h1 : n ≤ n + m := Nat.le_add_right n m
      have h2 : n * n ≤ (n + m) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
      omega
  refine (PolyTimeEFXFrom4.exists h4).mono ?_
  rintro n m I U X - ⟨hh, t, s, h⟩
  exact ⟨t, s, t, t, hh, h⟩

end EFXMultigraph.ED


open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ t s : Fin n, (∃ x, Resents U X t x) ∧ (∀ x y, Resents U X x y → x = t) ∧
        ¬ IsResented U X s ∧ s ≠ t ∧
        (∀ h, IsResented U X h →
          I.v h (U.b h t ∪ Aset U X h) < I.v h (X h) ∧
            I.v h (U.a h s ∪ (Aset U X h \ I.graph.Eij h s)) < I.v h (X h)) ∧
        I.v s (U.a s t ∪ Dset U X s) ≤ I.v s (X s) ∧
        (∀ i, ¬ IsResented U X i → i ≠ s → i ≠ t →
          Holds I.graph X i t (U.a i t) ∨ Holds I.graph X i s (U.a i s)) :=
  EFXMultigraph.ED.main
