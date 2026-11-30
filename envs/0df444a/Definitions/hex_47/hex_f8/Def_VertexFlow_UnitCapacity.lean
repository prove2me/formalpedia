-- Prove2me | Definitions.hex_47.hex_f8.Def_VertexFlow_UnitCapacity
-- name    : VertexFlow_UnitCapacity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:16:18.185991+00:00
-- url     : https://prove2.me/theorems/47f8ad02-3461-44e7-9cde-408fdaf6849c
-- title:
--   Unit vertex-capacity flows, augmenting paths and cut counting
-- statement:
--   A self-contained library of flows with unit vertex capacities on a finite vertex set. A flow is stored in pointer form: each vertex records its successor and predecessor on a flow path. The library defines
--
--   1. the residual graph and augmenting paths;
--   2. augmentation along a residual path, which raises the flow value by one;
--   3. augmentation realized as a sequence of single-cell writes along the path, walked backwards.
--
--   The main lemmas say that augmentation preserves the flow invariants, and that when no augmenting path exists, the set of vertices reachable in the residual graph yields a vertex cut whose size equals the flow value (the vertex form of Menger's theorem, with counting).
--
--   **Formalization Note.** These are definitions and supporting lemmas, sorry-free. Namespace `Flow`.
-- source:
--   Williamson & Shmoys, The Design of Approximation Algorithms (Cambridge Univ. Press, 2011), Section 10.2 (Baker's technique; dynamic programming over tree decompositions of bounded treewidth), and Robertson & Seymour, Graph Minors II (J. Algorithms 7, 1986) for balanced separators of graphs of bounded tree-width.

import Mathlib

-- ===== from Solutions/Flow/Basic.lean =====
section
/-! # Unit vertex-capacity flows in pointer form, and cut counting -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Flow

/-- The network: vertices `v < n` in `H`, adjacency, source side `pa`, sink side `pb`. -/
structure Net where
  inH : ℕ → Prop
  adj : ℕ → ℕ → Prop
  pa : ℕ → Prop
  pb : ℕ → Prop

/-- Flow in pointer form: `fv v ∈ {0,1}` is the flow through `v`; `pred v` is `0` (none),
`1` (from the source) or `u + 2` (from `u`); `succ v` is `0`, `1` (to the sink) or `u + 2`. -/
structure FState where
  fv : ℕ → ℕ
  pred : ℕ → ℕ
  succ : ℕ → ℕ

structure Inv (n : ℕ) (N : Net) (F : FState) : Prop where
  fv01 : ∀ v < n, F.fv v ≤ 1
  pred_iff : ∀ v < n, F.fv v = 1 ↔ F.pred v ≠ 0
  succ_iff : ∀ v < n, F.fv v = 1 ↔ F.succ v ≠ 0
  pred_lt : ∀ v < n, F.pred v < n + 2
  succ_lt : ∀ v < n, F.succ v < n + 2
  link : ∀ u < n, ∀ v < n, F.succ u = v + 2 ↔ F.pred v = u + 2
  src : ∀ v < n, F.pred v = 1 → N.pa v
  snk : ∀ v < n, F.succ v = 1 → N.pb v
  inH : ∀ v < n, F.fv v = 1 → N.inH v
  arc : ∀ u < n, ∀ v < n, F.succ u = v + 2 → N.adj u v

/-- Flow value. -/
def val (n : ℕ) (F : FState) : ℕ := ((Finset.range n).filter (fun v => F.pred v = 1)).card

/-- Residual arcs between split nodes `(v, false)` = in-copy, `(v, true)` = out-copy. -/
def Res (N : Net) (F : FState) : ℕ × Bool → ℕ × Bool → Prop
  | (v, false), (u, true) => (u = v ∧ F.fv v = 0 ∧ N.inH v) ∨ F.pred v = u + 2
  | (v, true), (u, false) => (N.adj v u ∧ N.inH v ∧ N.inH u) ∨ (u = v ∧ F.fv v = 1)
  | _, _ => False

section Count
variable {n : ℕ} {N : Net} {F : FState}

open Classical in
/-- Counting across a node set `Q`. -/
theorem count_le (hI : Inv n N F) (Q : ℕ × Bool → Prop)
    (Q1 : ∀ v < n, F.pred v = 1 → Q (v, false))
    (Q2 : ∀ v < n, F.succ v = 1 → ¬ Q (v, true))
    (Q3 : ∀ u < n, ∀ v < n, F.succ u = v + 2 → Q (u, true) → Q (v, false))
    (Q4 : ∀ v < n, F.fv v = 1 → Q (v, true) → Q (v, false)) :
    val n F + ((Finset.range n).filter (fun v => F.fv v = 1 ∧ Q (v, true))).card ≤
      ((Finset.range n).filter (fun v => F.fv v = 1 ∧ Q (v, false))).card := by
  set P1 := (Finset.range n).filter (fun v => F.pred v = 1)
  set P2 := (Finset.range n).filter (fun v => F.fv v = 1 ∧ 2 ≤ F.pred v ∧ Q (v, false))
  set R := (Finset.range n).filter (fun v => F.fv v = 1 ∧ Q (v, true))
  have hsplit : P1 ∪ P2 ⊆ (Finset.range n).filter (fun v => F.fv v = 1 ∧ Q (v, false)) := by
    intro v hv
    simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hv ⊢
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2, -, h3⟩
    · exact ⟨h1, (hI.pred_iff v h1).2 (by omega), Q1 v h1 h2⟩
    · exact ⟨h1, h2, h3⟩
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [P1, P2, Finset.mem_filter] at h1 h2; omega
  have hRP2 : R.card ≤ P2.card := by
    refine Finset.card_le_card_of_injOn (fun u => F.succ u - 2) ?_ ?_
    · intro u hu
      simp only [R, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hu
      obtain ⟨hu, hfu, hQ⟩ := hu
      have hs0 : F.succ u ≠ 0 := (hI.succ_iff u hu).1 hfu
      have hs1 : F.succ u ≠ 1 := fun h => Q2 u hu h hQ
      have hlt := hI.succ_lt u hu
      have hv : F.succ u - 2 < n := by omega
      have hsv : F.succ u = (F.succ u - 2) + 2 := by omega
      have hp := (hI.link u hu _ hv).1 hsv
      simp only [P2, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨hv, (hI.pred_iff _ hv).2 (by omega), by omega, Q3 u hu _ hv hsv hQ⟩
    · intro u hu u' hu' he
      simp only [R, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hu hu'
      simp only at he
      have h0 := (hI.succ_iff u hu.1).1 hu.2.1
      have h0' := (hI.succ_iff u' hu'.1).1 hu'.2.1
      have h1 : F.succ u ≠ 1 := fun h => Q2 u hu.1 h hu.2.2
      have h1' : F.succ u' ≠ 1 := fun h => Q2 u' hu'.1 h hu'.2.2
      have hlt := hI.succ_lt u hu.1
      have hv : F.succ u - 2 < n := by omega
      have e1 := (hI.link u hu.1 _ hv).1 (by omega)
      have e2 := (hI.link u' hu'.1 _ hv).1 (by omega)
      omega
  have := Finset.card_le_card hsplit
  rw [Finset.card_union_of_disjoint hdisj] at this
  show P1.card + R.card ≤ _
  omega

theorem card_filter_iff (s : Finset ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ s, p x ↔ q x) : (s.filter p).card = (s.filter q).card := by
  congr 1; exact Finset.filter_congr h

open Classical in
theorem count_le' (hI : Inv n N F) (Q : ℕ × Bool → Prop)
    (Q1 : ∀ v < n, F.pred v = 1 → Q (v, false))
    (Q2 : ∀ v < n, F.succ v = 1 → ¬ Q (v, true))
    (Q3 : ∀ u < n, ∀ v < n, F.succ u = v + 2 → Q (u, true) → Q (v, false))
    (Q4 : ∀ v < n, F.fv v = 1 → Q (v, true) → Q (v, false))
    (Pt Pf : ℕ → Prop) [DecidablePred Pt] [DecidablePred Pf]
    (ht : ∀ v, Pt v ↔ F.fv v = 1 ∧ Q (v, true)) (hf : ∀ v, Pf v ↔ F.fv v = 1 ∧ Q (v, false)) :
    val n F + ((Finset.range n).filter Pt).card ≤ ((Finset.range n).filter Pf).card := by
  have := count_le hI Q Q1 Q2 Q3 Q4
  rw [card_filter_iff _ Pt _ (fun x _ => ht x), card_filter_iff _ Pf _ (fun x _ => hf x)]
  exact this

open Classical in
/-- With the converse of `Q3`, the counting is exact. -/
theorem count_eq (hI : Inv n N F) (Q : ℕ × Bool → Prop)
    (Q1 : ∀ v < n, F.pred v = 1 → Q (v, false))
    (Q2 : ∀ v < n, F.succ v = 1 → ¬ Q (v, true))
    (Q3 : ∀ u < n, ∀ v < n, F.succ u = v + 2 → Q (u, true) → Q (v, false))
    (Q3' : ∀ u < n, ∀ v < n, F.pred v = u + 2 → Q (v, false) → Q (u, true))
    (Q4 : ∀ v < n, F.fv v = 1 → Q (v, true) → Q (v, false)) :
    val n F + ((Finset.range n).filter (fun v => F.fv v = 1 ∧ Q (v, true))).card =
      ((Finset.range n).filter (fun v => F.fv v = 1 ∧ Q (v, false))).card := by
  refine le_antisymm (count_le hI Q Q1 Q2 Q3 Q4) ?_
  set P1 := (Finset.range n).filter (fun v => F.pred v = 1)
  set P2 := (Finset.range n).filter (fun v => F.fv v = 1 ∧ 2 ≤ F.pred v ∧ Q (v, false))
  set R := (Finset.range n).filter (fun v => F.fv v = 1 ∧ Q (v, true))
  have hsub : (Finset.range n).filter (fun v => F.fv v = 1 ∧ Q (v, false)) ⊆ P1 ∪ P2 := by
    intro v hv
    simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hv ⊢
    have h0 := (hI.pred_iff v hv.1).1 hv.2.1
    by_cases h1 : F.pred v = 1
    · exact Or.inl ⟨hv.1, h1⟩
    · exact Or.inr ⟨hv.1, hv.2.1, by omega, hv.2.2⟩
  have hP2R : P2.card ≤ R.card := by
    refine Finset.card_le_card_of_injOn (fun v => F.pred v - 2) ?_ ?_
    · intro v hv
      simp only [P2, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv
      obtain ⟨hv, hfv, h2, hQ⟩ := hv
      have hlt := hI.pred_lt v hv
      have hu : F.pred v - 2 < n := by omega
      have hpv : F.pred v = (F.pred v - 2) + 2 := by omega
      have hs := (hI.link _ hu v hv).2 hpv
      simp only [R, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨hu, (hI.succ_iff _ hu).2 (by omega), Q3' _ hu v hv hpv hQ⟩
    · intro v hv v' hv' he
      simp only [P2, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv hv'
      simp only at he
      have hlt := hI.pred_lt v hv.1
      have hu : F.pred v - 2 < n := by omega
      have e1 := (hI.link _ hu v hv.1).2 (by omega)
      have e2 := (hI.link _ hu v' hv'.1).2 (by omega)
      omega
  have := Finset.card_le_card hsub
  have h3 := Finset.card_union_le P1 P2
  show _ ≤ P1.card + R.card
  omega


theorem card_sub_of_imp (E : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ v ∈ E, Q v → P v) :
    (E.filter (fun v => P v ∧ ¬ Q v)).card + (E.filter Q).card = (E.filter P).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h v h1 h2⟩
    · rintro ⟨h1, h2⟩; by_cases hq : Q v
      · exact Or.inr ⟨h1, hq⟩
      · exact Or.inl ⟨h1, h2, hq⟩
  · rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h1.2.2 h2.2

open Classical in
/-- At a failed search: the visited set `Vis` is closed, contains the sources and no sink;
then the cut `Y` has exactly `val` vertices. -/
theorem cut_eq_val (hI : Inv n N F) (Vis : ℕ × Bool → Prop)
    (hsrc : ∀ v < n, N.pa v → N.inH v → Vis (v, false))
    (hsnk : ∀ v < n, N.pb v → ¬ Vis (v, true))
    (hcl : ∀ x y, x.1 < n → y.1 < n → Vis x → Res N F x y → Vis y)
    (hVH : ∀ v < n, Vis (v, false) → N.inH v) :
    ((Finset.range n).filter (fun v => Vis (v, false) ∧ ¬ Vis (v, true))).card = val n F := by
  have hfv1 : ∀ v < n, F.fv v ≠ 0 → F.fv v = 1 := fun v hv h => by have := hI.fv01 v hv; omega
  have key := count_eq hI Vis
    (fun v hv h => hsrc v hv (hI.src v hv h) (hI.inH v hv ((hI.pred_iff v hv).2 (by omega))))
    (fun v hv h => hsnk v hv (hI.snk v hv h))
    (fun u hu v hv h hQ => by
      have hfu := (hI.succ_iff u hu).2 (by omega)
      have hfv := (hI.pred_iff v hv).2 (by rw [(hI.link u hu v hv).1 h]; omega)
      exact hcl (u, true) (v, false) hu hv hQ (Or.inl ⟨hI.arc u hu v hv h, hI.inH u hu hfu, hI.inH v hv hfv⟩))
    (fun u hu v hv h hQ => hcl (v, false) (u, true) hv hu hQ (Or.inr h))
    (fun v hv h hQ => hcl (v, true) (v, false) hv hv hQ (Or.inr ⟨rfl, h⟩))
  have hY : (Finset.range n).filter (fun v => Vis (v, false) ∧ ¬ Vis (v, true)) =
      (Finset.range n).filter (fun v => (F.fv v = 1 ∧ Vis (v, false)) ∧ ¬ (F.fv v = 1 ∧ Vis (v, true))) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hv, h1, h2⟩
      have : F.fv v = 1 := by
        by_contra h0
        have h00 : F.fv v = 0 := by have := hI.fv01 v hv; omega
        exact h2 (hcl (v, false) (v, true) hv hv h1 (Or.inl ⟨rfl, h00, hVH v hv h1⟩))
      exact ⟨hv, ⟨this, h1⟩, fun h => h2 h.2⟩
    · rintro ⟨hv, ⟨h1, h2⟩, h3⟩; exact ⟨hv, h2, fun h => h3 ⟨h1, h⟩⟩
  have hsub := card_sub_of_imp (Finset.range n) (fun v => F.fv v = 1 ∧ Vis (v, false))
    (fun v => F.fv v = 1 ∧ Vis (v, true)) (fun v hv h =>
      ⟨h.1, hcl (v, true) (v, false) (Finset.mem_range.1 hv) (Finset.mem_range.1 hv) h.2
        (Or.inr ⟨rfl, h.1⟩)⟩)
  rw [hY]
  omega

open Classical in
/-- Weak duality: a separation `(A, Xs, B)` of the vertex set bounds the flow value by the number
of separator vertices that carry flow. -/
theorem val_le_sep (hI : Inv n N F) (A Xs : ℕ → Prop)
    (hpa : ∀ v < n, N.pa v → A v) (hpb : ∀ v < n, N.pb v → ¬ A v)
    (hsep : ∀ u < n, ∀ v < n, A u → N.adj u v → N.inH u → N.inH v → A v ∨ Xs v) :
    val n F ≤ ((Finset.range n).filter (fun v => F.fv v = 1 ∧ Xs v ∧ ¬ A v)).card := by
  have key := count_le' hI (fun x => A x.1 ∨ (x.2 = false ∧ Xs x.1))
    (fun v hv h => Or.inl (hpa v hv (hI.src v hv h)))
    (fun v hv h hQ => by
      rcases hQ with hQ | ⟨hQ, -⟩
      · exact hpb v hv (hI.snk v hv h) hQ
      · simp at hQ)
    (fun u hu v hv h hQ => by
      rcases hQ with hQ | ⟨hQ, -⟩
      · have hfu := (hI.succ_iff u hu).2 (by omega)
        have hfv := (hI.pred_iff v hv).2 (by rw [(hI.link u hu v hv).1 h]; omega)
        rcases hsep u hu v hv hQ (hI.arc u hu v hv h) (hI.inH u hu hfu) (hI.inH v hv hfv) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨rfl, h1⟩
      · simp at hQ)
    (fun v hv h hQ => by
      rcases hQ with hQ | ⟨hQ, -⟩
      · exact Or.inl hQ
      · simp at hQ)
    (fun v => F.fv v = 1 ∧ A v) (fun v => F.fv v = 1 ∧ (A v ∨ Xs v))
    (fun v => by simp) (fun v => by simp)
  have h1 : ((Finset.range n).filter (fun v => F.fv v = 1 ∧ (A v ∨ Xs v))) ⊆
      ((Finset.range n).filter (fun v => F.fv v = 1 ∧ A v)) ∪
        ((Finset.range n).filter (fun v => F.fv v = 1 ∧ Xs v ∧ ¬ A v)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
    by_cases hA : A v
    · exact Or.inl ⟨hv.1, hv.2.1, hA⟩
    · rcases hv.2.2 with h | h
      · exact absurd h hA
      · exact Or.inr ⟨hv.1, hv.2.1, h, hA⟩
  have c1 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  omega
end Count

end Flow
end WSL
end

-- ===== from Solutions/Flow/Aug.lean =====
section
/-! # Augmenting along a residual path -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Flow

/-- A residual source–sink path `s → (a 0)ᵢₙ → (b 0)ₒᵤₜ → (a 1)ᵢₙ → ⋯ → (b m)ₒᵤₜ → t`. -/
structure APath (n : ℕ) (N : Net) (F : FState) (m : ℕ) (a b : ℕ → ℕ) : Prop where
  alt : ∀ j ≤ m, a j < n
  blt : ∀ j ≤ m, b j < n
  ainj : ∀ i ≤ m, ∀ j ≤ m, a i = a j → i = j
  binj : ∀ i ≤ m, ∀ j ≤ m, b i = b j → i = j
  head : N.pa (a 0) ∧ N.inH (a 0)
  last : N.pb (b m)
  inArc : ∀ j ≤ m, (b j = a j ∧ F.fv (a j) = 0 ∧ N.inH (a j)) ∨ F.pred (a j) = b j + 2
  outArc : ∀ j < m, (N.adj (b j) (a (j + 1)) ∧ N.inH (b j) ∧ N.inH (a (j + 1))) ∨
    (a (j + 1) = b j ∧ F.fv (b j) = 1)

/-- New predecessor of `a j`. -/
def newPred (m : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 1 else if b (j - 1) = a j then 0 else b (j - 1) + 2

/-- New successor of `b j`. -/
def newSucc (m : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = m then 1 else if a (j + 1) = b j then 0 else a (j + 1) + 2

open Classical in
noncomputable def augF (F : FState) (m : ℕ) (a b : ℕ → ℕ) : FState where
  pred v := if h : ∃ i ≤ m, a i = v then newPred m a b (Classical.choose h) else F.pred v
  succ v := if h : ∃ i ≤ m, b i = v then newSucc m a b (Classical.choose h) else F.succ v
  fv v :=
    if ∃ i ≤ m, a i = v ∧ b i = v then 1
    else if ∃ i < m, b i = v ∧ a (i + 1) = v then 0 else F.fv v

section
variable {n : ℕ} {N : Net} {F : FState} {m : ℕ} {a b : ℕ → ℕ}

theorem augF_pred_a (P : APath n N F m a b) {j : ℕ} (hj : j ≤ m) :
    (augF F m a b).pred (a j) = newPred m a b j := by
  have h : ∃ i ≤ m, a i = a j := ⟨j, hj, rfl⟩
  simp only [augF, dif_pos h]
  have hc := Classical.choose_spec h
  rw [P.ainj _ hc.1 _ hj hc.2]

theorem augF_pred_other {v : ℕ} (hv : ∀ i ≤ m, a i ≠ v) : (augF F m a b).pred v = F.pred v := by
  have h : ¬ ∃ i ≤ m, a i = v := fun ⟨i, hi, he⟩ => hv i hi he
  simp only [augF, dif_neg h]

theorem augF_succ_b (P : APath n N F m a b) {j : ℕ} (hj : j ≤ m) :
    (augF F m a b).succ (b j) = newSucc m a b j := by
  have h : ∃ i ≤ m, b i = b j := ⟨j, hj, rfl⟩
  simp only [augF, dif_pos h]
  have hc := Classical.choose_spec h
  rw [P.binj _ hc.1 _ hj hc.2]

theorem augF_succ_other {v : ℕ} (hv : ∀ i ≤ m, b i ≠ v) : (augF F m a b).succ v = F.succ v := by
  have h : ¬ ∃ i ≤ m, b i = v := fun ⟨i, hi, he⟩ => hv i hi he
  simp only [augF, dif_neg h]

theorem augF_fv (v : ℕ) : (augF F m a b).fv v =
    if ∃ i ≤ m, a i = v ∧ b i = v then 1
    else if ∃ i < m, b i = v ∧ a (i + 1) = v then 0 else F.fv v := by
  simp only [augF]


/-- Facts about the arc entering `(b j)ₒᵤₜ` from `(a j)ᵢₙ`. -/
theorem inArc_cases (hI : Inv n N F) (hirr : ∀ v, ¬ N.adj v v) (P : APath n N F m a b) {j : ℕ}
    (hj : j ≤ m) :
    (b j = a j ∧ F.fv (a j) = 0 ∧ F.pred (a j) = 0 ∧ F.succ (a j) = 0 ∧ N.inH (a j)) ∨
    (b j ≠ a j ∧ F.pred (a j) = b j + 2 ∧ F.succ (b j) = a j + 2 ∧ F.fv (a j) = 1 ∧ F.fv (b j) = 1) := by
  have ha := P.alt j hj
  have hb := P.blt j hj
  rcases P.inArc j hj with ⟨h1, h2, h3⟩ | h
  · left
    refine ⟨h1, h2, ?_, ?_, h3⟩
    · by_contra hc; have := (hI.pred_iff _ ha).2 hc; omega
    · by_contra hc; have := (hI.succ_iff _ ha).2 hc; omega
  · right
    have hs := (hI.link _ hb _ ha).2 h
    have hne : b j ≠ a j := fun he => hirr _ (by have := hI.arc _ hb _ ha hs; rwa [he] at this)
    exact ⟨hne, h, hs, (hI.pred_iff _ ha).2 (by omega), (hI.succ_iff _ hb).2 (by omega)⟩

theorem not_pred_eq (hI : Inv n N F) (hirr : ∀ v, ¬ N.adj v v) (P : APath n N F m a b) {j : ℕ}
    (hj : j ≤ m) {u : ℕ} (hu : ∀ i ≤ m, b i ≠ u) : F.pred (a j) ≠ u + 2 := by
  intro h
  rcases inArc_cases hI hirr P hj with ⟨-, -, h0, -⟩ | ⟨-, h2, -⟩
  · omega
  · exact hu j hj (by omega)

theorem augF_inv (hI : Inv n N F) (hirr : ∀ v, ¬ N.adj v v) (P : APath n N F m a b) :
    Inv n N (augF F m a b) ∧ val n (augF F m a b) = val n F + 1 := by
  classical
  -- helper: classify a vertex as an `a`
  have fvA : ∀ j ≤ m, (augF F m a b).fv (a j) =
      if b j = a j then 1 else if 1 ≤ j ∧ b (j - 1) = a j then 0 else F.fv (a j) := by
    intro j hj
    rw [augF_fv]
    by_cases h1 : b j = a j
    · rw [if_pos ⟨j, hj, rfl, h1⟩, if_pos h1]
    · have hn1 : ¬ ∃ i ≤ m, a i = a j ∧ b i = a j := by
        rintro ⟨i, hi, e1, e2⟩; have := P.ainj _ hi _ hj e1; subst this; exact h1 e2
      rw [if_neg hn1, if_neg h1]
      by_cases h2 : 1 ≤ j ∧ b (j - 1) = a j
      · rw [if_pos ⟨j - 1, by omega, h2.2, by rw [show j - 1 + 1 = j by omega]⟩, if_pos h2]
      · have hn2 : ¬ ∃ i < m, b i = a j ∧ a (i + 1) = a j := by
          rintro ⟨i, hi, e1, e2⟩
          have := P.ainj _ (by omega) _ hj e2
          exact h2 ⟨by omega, by rw [show j - 1 = i by omega]; exact e1⟩
        rw [if_neg hn2, if_neg h2]
  have fvB : ∀ j ≤ m, (augF F m a b).fv (b j) =
      if a j = b j then 1 else if j < m ∧ a (j + 1) = b j then 0 else F.fv (b j) := by
    intro j hj
    rw [augF_fv]
    by_cases h1 : a j = b j
    · rw [if_pos ⟨j, hj, h1, rfl⟩, if_pos h1]
    · have hn1 : ¬ ∃ i ≤ m, a i = b j ∧ b i = b j := by
        rintro ⟨i, hi, e1, e2⟩; have := P.binj _ hi _ hj e2; subst this; exact h1 e1
      rw [if_neg hn1, if_neg h1]
      by_cases h2 : j < m ∧ a (j + 1) = b j
      · rw [if_pos ⟨j, h2.1, rfl, h2.2⟩, if_pos h2]
      · have hn2 : ¬ ∃ i < m, b i = b j ∧ a (i + 1) = b j := by
          rintro ⟨i, hi, e1, e2⟩
          have := P.binj _ (by omega) _ hj e1
          subst this; exact h2 ⟨hi, e2⟩
        rw [if_neg hn2, if_neg h2]
  have fvO : ∀ v, (∀ i ≤ m, a i ≠ v) → (augF F m a b).fv v = F.fv v := by
    intro v hv
    rw [augF_fv, if_neg (fun ⟨i, hi, e, _⟩ => hv i hi e),
      if_neg (fun ⟨i, hi, _, e⟩ => hv (i + 1) (by omega) e)]
  have fvO' : ∀ v, (∀ i ≤ m, b i ≠ v) → (augF F m a b).fv v = F.fv v := by
    intro v hv
    rw [augF_fv, if_neg (fun ⟨i, hi, _, e⟩ => hv i hi e),
      if_neg (fun ⟨i, hi, e, _⟩ => hv i (by omega) e)]
  have fv01' : ∀ v < n, (augF F m a b).fv v ≤ 1 := by
    intro v hv; rw [augF_fv]; split_ifs <;> first | omega | exact hI.fv01 v hv
  refine ⟨⟨fv01', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- pred_iff
    intro v hv
    by_cases hA : ∃ j ≤ m, a j = v
    · obtain ⟨j, hj, rfl⟩ := hA
      rw [augF_pred_a P hj, fvA j hj]
      unfold newPred
      by_cases hb : b j = a j
      · have : ¬ (1 ≤ j ∧ b (j - 1) = a j) := fun h => by
          have := P.binj _ hj _ (by omega) (hb.trans h.2.symm); omega
        rw [if_pos hb]
        by_cases h0 : j = 0
        · simp [h0]
        · rw [if_neg h0, if_neg (fun h => this ⟨by omega, h⟩)]; simp
      · rw [if_neg hb]
        by_cases h2 : 1 ≤ j ∧ b (j - 1) = a j
        · rw [if_pos h2, if_neg (by omega), if_pos h2.2]; simp
        · rw [if_neg h2]
          rcases inArc_cases hI hirr P hj with ⟨h, -⟩ | ⟨-, -, -, hf, -⟩
          · exact absurd h hb
          · rw [hf]; simp only [true_iff]
            split_ifs with h0 h1 <;> first | omega | exact absurd ⟨by omega, h1⟩ h2
    · push Not at hA
      rw [augF_pred_other hA, fvO v hA]; exact hI.pred_iff v hv
  · -- succ_iff
    intro v hv
    by_cases hB : ∃ j ≤ m, b j = v
    · obtain ⟨j, hj, rfl⟩ := hB
      rw [augF_succ_b P hj, fvB j hj]
      unfold newSucc
      by_cases ha : a j = b j
      · have : ¬ (j < m ∧ a (j + 1) = b j) := fun h => by
          have := P.ainj _ hj _ (by omega) (ha.trans h.2.symm); omega
        rw [if_pos ha]
        by_cases h0 : j = m
        · simp [h0]
        · rw [if_neg h0, if_neg (fun h => this ⟨by omega, h⟩)]; simp
      · rw [if_neg ha]
        by_cases h2 : j < m ∧ a (j + 1) = b j
        · rw [if_pos h2, if_neg (by omega), if_pos h2.2]; simp
        · rw [if_neg h2]
          rcases inArc_cases hI hirr P hj with ⟨h, -⟩ | ⟨-, -, -, -, hf⟩
          · exact absurd h.symm ha
          · rw [hf]; simp only [true_iff]
            split_ifs with h0 h1 <;> first | omega | exact absurd ⟨by omega, h1⟩ h2
    · push Not at hB
      rw [augF_succ_other hB, fvO' v hB]; exact hI.succ_iff v hv
  · -- pred_lt
    intro v hv
    by_cases hA : ∃ j ≤ m, a j = v
    · obtain ⟨j, hj, rfl⟩ := hA
      rw [augF_pred_a P hj]; unfold newPred
      split_ifs <;> first | omega | (have := P.blt (j - 1) (by omega); omega)
    · push Not at hA; rw [augF_pred_other hA]; exact hI.pred_lt v hv
  · -- succ_lt
    intro v hv
    by_cases hB : ∃ j ≤ m, b j = v
    · obtain ⟨j, hj, rfl⟩ := hB
      rw [augF_succ_b P hj]; unfold newSucc
      split_ifs <;> first | omega | (have := P.alt (j + 1) (by omega); omega)
    · push Not at hB; rw [augF_succ_other hB]; exact hI.succ_lt v hv
  · -- link
    intro u hu v hv
    by_cases hB : ∃ k ≤ m, b k = u
    · obtain ⟨k, hk, rfl⟩ := hB
      rw [augF_succ_b P hk]
      by_cases hA : ∃ j ≤ m, a j = v
      · obtain ⟨j, hj, rfl⟩ := hA
        rw [augF_pred_a P hj]
        unfold newSucc newPred
        constructor
        · intro h
          split_ifs at h with h1 h2 <;> try omega
          have hj' := P.ainj (k + 1) (by omega) j hj (by omega)
          subst hj'
          rw [if_neg (by omega), show k + 1 - 1 = k by omega, if_neg (fun e => h2 e.symm)]
        · intro h
          split_ifs at h with h1 h2 <;> try omega
          have hk' := P.binj (j - 1) (by omega) k hk (by omega)
          subst hk'
          rw [if_neg (by omega), show j - 1 + 1 = j by omega, if_neg (fun e => h2 e.symm)]
      · push Not at hA
        rw [augF_pred_other hA]
        constructor
        · intro h; unfold newSucc at h
          split_ifs at h with h1 h2 <;> try omega
          exact absurd (by omega : a (k + 1) = v) (hA (k + 1) (by omega))
        · intro h
          exfalso
          have hs := (hI.link _ (P.blt k hk) v hv).2 h
          rcases inArc_cases hI hirr P hk with ⟨h1, -, -, h4, -⟩ | ⟨-, -, h3, -⟩
          · rw [h1] at hs; omega
          · exact hA k hk (by omega)
    · push Not at hB
      rw [augF_succ_other hB]
      by_cases hA : ∃ j ≤ m, a j = v
      · obtain ⟨j, hj, rfl⟩ := hA
        rw [augF_pred_a P hj]
        constructor
        · intro h
          exact absurd ((hI.link u hu _ (P.alt j hj)).1 h) (not_pred_eq hI hirr P hj hB)
        · intro h; unfold newPred at h
          split_ifs at h with h1 h2 <;> try omega
          exact absurd (by omega : b (j - 1) = u) (hB (j - 1) (by omega))
      · push Not at hA
        rw [augF_pred_other hA]; exact hI.link u hu v hv
  · -- src
    intro v hv h
    by_cases hA : ∃ j ≤ m, a j = v
    · obtain ⟨j, hj, rfl⟩ := hA
      rw [augF_pred_a P hj] at h; unfold newPred at h
      split_ifs at h with h1 h2 <;> try omega
      subst h1; exact P.head.1
    · push Not at hA; rw [augF_pred_other hA] at h; exact hI.src v hv h
  · -- snk
    intro v hv h
    by_cases hB : ∃ j ≤ m, b j = v
    · obtain ⟨j, hj, rfl⟩ := hB
      rw [augF_succ_b P hj] at h; unfold newSucc at h
      split_ifs at h with h1 h2 <;> try omega
      subst h1; exact P.last
    · push Not at hB; rw [augF_succ_other hB] at h; exact hI.snk v hv h
  · -- inH
    intro v hv h
    rw [augF_fv] at h
    split_ifs at h with h1 h2
    · obtain ⟨i, hi, e1, e2⟩ := h1
      rcases inArc_cases hI hirr P hi with ⟨-, -, -, -, h5⟩ | ⟨h6, -⟩
      · rw [← e1]; exact h5
      · exact absurd (e2.trans e1.symm) h6
    · exact hI.inH v hv h
  · -- arc
    intro u hu v hv h
    by_cases hB : ∃ k ≤ m, b k = u
    · obtain ⟨k, hk, rfl⟩ := hB
      rw [augF_succ_b P hk] at h; unfold newSucc at h
      split_ifs at h with h1 h2 <;> try omega
      have hv' : v = a (k + 1) := by omega
      subst hv'
      rcases P.outArc k (by omega) with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h3
      · exact absurd h3 h2
    · push Not at hB; rw [augF_succ_other hB] at h; exact hI.arc u hu v hv h
  · -- value
    unfold val
    have hset : (Finset.range n).filter (fun v => (augF F m a b).pred v = 1) =
        insert (a 0) ((Finset.range n).filter (fun v => F.pred v = 1)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hv, h⟩
        by_cases hA : ∃ j ≤ m, a j = v
        · obtain ⟨j, hj, rfl⟩ := hA
          rw [augF_pred_a P hj] at h; unfold newPred at h
          split_ifs at h with h1 h2 <;> try omega
          left; rw [h1]
        · push Not at hA; rw [augF_pred_other hA] at h; exact Or.inr ⟨hv, h⟩
      · rintro (rfl | ⟨hv, h⟩)
        · refine ⟨P.alt 0 (by omega), ?_⟩
          rw [augF_pred_a P (Nat.zero_le m)]; simp [newPred]
        · refine ⟨hv, ?_⟩
          have hA : ∀ i ≤ m, a i ≠ v := by
            intro i hi he; subst he
            rcases inArc_cases hI hirr P hi with ⟨-, -, h0, -⟩ | ⟨-, h2, -⟩ <;> omega
          rw [augF_pred_other hA]; exact h
    rw [hset, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, not_and]
    intro _ h
    rcases inArc_cases hI hirr P (Nat.zero_le m) with ⟨-, -, h0, -⟩ | ⟨-, h2, -⟩ <;> omega
end

end Flow
end WSL
end

-- ===== from Solutions/Flow/Seq.lean =====
section
/-! # Augmentation as a sequence of writes along the path, walked backwards -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Flow

open Classical in
/-- Partial augmentation: arcs `(a i)ᵢₙ → (b i)ₒᵤₜ` done for `i ≥ li`, arcs
`(b i)ₒᵤₜ → (a (i+1))ᵢₙ` done for `i ≥ lo`, the sink arc always, the source arc iff `src`. -/
noncomputable def augT (F : FState) (m : ℕ) (a b : ℕ → ℕ) (li lo : ℕ) (src : Bool) : FState where
  pred v := if h : ∃ i ≤ m, a i = v ∧ (i = 0 → src = true) ∧ (0 < i → lo ≤ i - 1) then
      newPred m a b (Classical.choose h) else F.pred v
  succ v := if h : ∃ i ≤ m, b i = v ∧ (i < m → lo ≤ i) then newSucc m a b (Classical.choose h)
    else F.succ v
  fv v :=
    if ∃ i ≤ m, li ≤ i ∧ a i = v ∧ b i = v then 1
    else if ∃ i < m, lo ≤ i ∧ b i = v ∧ a (i + 1) = v then 0 else F.fv v

def FState.setFv (F : FState) (v c : ℕ) : FState := { F with fv := Function.update F.fv v c }
def FState.setPred (F : FState) (v c : ℕ) : FState := { F with pred := Function.update F.pred v c }
def FState.setSucc (F : FState) (v c : ℕ) : FState := { F with succ := Function.update F.succ v c }

section
variable {n : ℕ} {N : Net} {F : FState} {m : ℕ} {a b : ℕ → ℕ}

theorem fs_ext {F G : FState} (h1 : F.fv = G.fv) (h2 : F.pred = G.pred) (h3 : F.succ = G.succ) :
    F = G := by
  cases F; cases G; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

/-- Injectivity of the two vertex sequences. -/
structure Inj (m : ℕ) (a b : ℕ → ℕ) : Prop where
  ainj : ∀ i ≤ m, ∀ j ≤ m, a i = a j → i = j
  binj : ∀ i ≤ m, ∀ j ≤ m, b i = b j → i = j

theorem augT_pred_a (hI : Inj m a b) (li lo : ℕ) (src : Bool) {j : ℕ} (hj : j ≤ m) :
    (augT F m a b li lo src).pred (a j) =
      if (j = 0 → src = true) ∧ (0 < j → lo ≤ j - 1) then newPred m a b j else F.pred (a j) := by
  classical
  simp only [augT]
  by_cases h : (j = 0 → src = true) ∧ (0 < j → lo ≤ j - 1)
  · have h' : ∃ i ≤ m, a i = a j ∧ (i = 0 → src = true) ∧ (0 < i → lo ≤ i - 1) := ⟨j, hj, rfl, h⟩
    rw [dif_pos h', if_pos h]
    have hc := Classical.choose_spec h'
    rw [hI.ainj _ hc.1 _ hj hc.2.1]
  · have h' : ¬ ∃ i ≤ m, a i = a j ∧ (i = 0 → src = true) ∧ (0 < i → lo ≤ i - 1) := by
      rintro ⟨i, hi, e, h2⟩; rw [hI.ainj _ hi _ hj e] at h2; exact h h2
    rw [dif_neg h', if_neg h]

theorem augT_pred_other (li lo : ℕ) (src : Bool) {v : ℕ} (hv : ∀ i ≤ m, a i ≠ v) :
    (augT F m a b li lo src).pred v = F.pred v := by
  classical
  simp only [augT]
  rw [dif_neg (fun ⟨i, hi, e, _⟩ => hv i hi e)]

theorem augT_succ_b (hI : Inj m a b) (li lo : ℕ) (src : Bool) {j : ℕ} (hj : j ≤ m) :
    (augT F m a b li lo src).succ (b j) =
      if (j < m → lo ≤ j) then newSucc m a b j else F.succ (b j) := by
  classical
  simp only [augT]
  by_cases h : (j < m → lo ≤ j)
  · have h' : ∃ i ≤ m, b i = b j ∧ (i < m → lo ≤ i) := ⟨j, hj, rfl, h⟩
    rw [dif_pos h', if_pos h]
    have hc := Classical.choose_spec h'
    rw [hI.binj _ hc.1 _ hj hc.2.1]
  · have h' : ¬ ∃ i ≤ m, b i = b j ∧ (i < m → lo ≤ i) := by
      rintro ⟨i, hi, e, h2⟩; rw [hI.binj _ hi _ hj e] at h2; exact h h2
    rw [dif_neg h', if_neg h]

theorem augT_succ_other (li lo : ℕ) (src : Bool) {v : ℕ} (hv : ∀ i ≤ m, b i ≠ v) :
    (augT F m a b li lo src).succ v = F.succ v := by
  classical
  simp only [augT]
  rw [dif_neg (fun ⟨i, hi, e, _⟩ => hv i hi e)]

theorem augT_fv (li lo : ℕ) (src : Bool) (v : ℕ) : (augT F m a b li lo src).fv v =
    if ∃ i ≤ m, li ≤ i ∧ a i = v ∧ b i = v then 1
    else if ∃ i < m, lo ≤ i ∧ b i = v ∧ a (i + 1) = v then 0 else F.fv v := by
  simp only [augT]

/-- Generic pointwise comparison for the `pred` field. -/
theorem pred_eq_of (hI : Inj m a b) (G H : FState)
    (ha : ∀ j ≤ m, G.pred (a j) = H.pred (a j)) (ho : ∀ v, (∀ i ≤ m, a i ≠ v) → G.pred v = H.pred v) :
    G.pred = H.pred := by
  funext v
  by_cases h : ∃ j ≤ m, a j = v
  · obtain ⟨j, hj, rfl⟩ := h; exact ha j hj
  · push Not at h; exact ho v h

theorem succ_eq_of (hI : Inj m a b) (G H : FState)
    (hb : ∀ j ≤ m, G.succ (b j) = H.succ (b j)) (ho : ∀ v, (∀ i ≤ m, b i ≠ v) → G.succ v = H.succ v) :
    G.succ = H.succ := by
  funext v
  by_cases h : ∃ j ≤ m, b j = v
  · obtain ⟨j, hj, rfl⟩ := h; exact hb j hj
  · push Not at h; exact ho v h

theorem augT_final (hI : Inj m a b) : augT F m a b 0 0 true = augF F m a b := by
  classical
  have P' : ∀ j ≤ m, (augF F m a b).pred (a j) = newPred m a b j := by
    intro j hj
    have h : ∃ i ≤ m, a i = a j := ⟨j, hj, rfl⟩
    simp only [augF, dif_pos h]
    have hc := Classical.choose_spec h
    rw [hI.ainj _ hc.1 _ hj hc.2]
  have S' : ∀ j ≤ m, (augF F m a b).succ (b j) = newSucc m a b j := by
    intro j hj
    have h : ∃ i ≤ m, b i = b j := ⟨j, hj, rfl⟩
    simp only [augF, dif_pos h]
    have hc := Classical.choose_spec h
    rw [hI.binj _ hc.1 _ hj hc.2]
  refine fs_ext ?_ ?_ ?_
  · funext v; rw [augT_fv]; simp only [augF, Nat.zero_le, true_and]
  · refine pred_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
    · rw [augT_pred_a hI _ _ _ hj, if_pos ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩, P' j hj]
    · rw [augT_pred_other _ _ _ hv]
      simp only [augF]; rw [dif_neg (fun h => by obtain ⟨i, hi, e⟩ := h; exact hv i hi e)]
  · refine succ_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
    · rw [augT_succ_b hI _ _ _ hj, if_pos (fun _ => Nat.zero_le _), S' j hj]
    · rw [augT_succ_other _ _ _ hv]
      simp only [augF]; rw [dif_neg (fun h => by obtain ⟨i, hi, e⟩ := h; exact hv i hi e)]

@[simp] theorem setFv_fv (F : FState) (v c : ℕ) : (F.setFv v c).fv = Function.update F.fv v c := rfl
@[simp] theorem setFv_pred (F : FState) (v c : ℕ) : (F.setFv v c).pred = F.pred := rfl
@[simp] theorem setFv_succ (F : FState) (v c : ℕ) : (F.setFv v c).succ = F.succ := rfl
@[simp] theorem setPred_fv (F : FState) (v c : ℕ) : (F.setPred v c).fv = F.fv := rfl
@[simp] theorem setPred_pred (F : FState) (v c : ℕ) : (F.setPred v c).pred = Function.update F.pred v c := rfl
@[simp] theorem setPred_succ (F : FState) (v c : ℕ) : (F.setPred v c).succ = F.succ := rfl
@[simp] theorem setSucc_fv (F : FState) (v c : ℕ) : (F.setSucc v c).fv = F.fv := rfl
@[simp] theorem setSucc_pred (F : FState) (v c : ℕ) : (F.setSucc v c).pred = F.pred := rfl
@[simp] theorem setSucc_succ (F : FState) (v c : ℕ) : (F.setSucc v c).succ = Function.update F.succ v c := rfl

theorem augT_base (hI : Inj m a b) : augT F m a b (m + 1) m false = F.setSucc (b m) 1 := by
  refine fs_ext ?_ ?_ ?_
  · funext v; rw [augT_fv, if_neg (fun ⟨i, hi, h, _⟩ => by omega),
      if_neg (fun ⟨i, hi, h, _⟩ => by omega)]; rfl
  · refine pred_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
    · rw [augT_pred_a hI _ _ _ hj, if_neg (fun ⟨h1, h2⟩ => by
        rcases Nat.eq_zero_or_pos j with h | h
        · exact absurd (h1 h) (by simp)
        · have := h2 h; omega)]; rfl
    · rw [augT_pred_other _ _ _ hv]; rfl
  · refine succ_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
    · rw [augT_succ_b hI _ _ _ hj]
      simp only [setSucc_succ]
      by_cases h : j = m
      · subst h; rw [if_pos (fun h => absurd h (lt_irrefl _))]; simp [newSucc]
      · rw [if_neg (fun h' => by have := h' (by omega); omega), Function.update_of_ne
          (fun e => h (hI.binj _ hj _ le_rfl e))]
    · rw [augT_succ_other _ _ _ hv]; simp only [setSucc_succ]
      rw [Function.update_of_ne (fun e => hv m le_rfl e.symm)]

theorem augT_stepA (hI : Inj m a b) {J : ℕ} (hJ : J ≤ m) :
    augT F m a b J J false =
      if a J = b J then (augT F m a b (J + 1) J false).setFv (a J) 1 else augT F m a b (J + 1) J false := by
  have key : ∀ v, (augT F m a b J J false).fv v =
      if a J = b J ∧ v = a J then 1 else (augT F m a b (J + 1) J false).fv v := by
    intro v
    rw [augT_fv, augT_fv]
    by_cases h : a J = b J ∧ v = a J
    · rw [if_pos ⟨J, hJ, le_rfl, h.2.symm, h.1.symm.trans h.2.symm⟩, if_pos h]
    · rw [if_neg h]
      congr 1
      apply propext
      constructor
      · rintro ⟨i, hi, h1, h2, h3⟩
        refine ⟨i, hi, ?_, h2, h3⟩
        by_contra hc
        have : i = J := by omega
        subst this; exact h ⟨h2.trans h3.symm, h2.symm⟩
      · rintro ⟨i, hi, h1, h2, h3⟩; exact ⟨i, hi, by omega, h2, h3⟩
  have hp : (augT F m a b J J false).pred = (augT F m a b (J + 1) J false).pred := by
    refine pred_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
    · rw [augT_pred_a hI _ _ _ hj, augT_pred_a hI _ _ _ hj]
    · rw [augT_pred_other _ _ _ hv, augT_pred_other _ _ _ hv]
  have hs : (augT F m a b J J false).succ = (augT F m a b (J + 1) J false).succ := by
    refine succ_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
    · rw [augT_succ_b hI _ _ _ hj, augT_succ_b hI _ _ _ hj]
    · rw [augT_succ_other _ _ _ hv, augT_succ_other _ _ _ hv]
  split_ifs with h
  · refine fs_ext ?_ (by simpa using hp) (by simpa using hs)
    funext v; rw [key]; simp only [setFv_fv, Function.update_apply]
    by_cases hv : v = a J
    · rw [if_pos ⟨h, hv⟩, if_pos hv]
    · rw [if_neg (fun h' => hv h'.2), if_neg hv]
  · refine fs_ext ?_ hp hs
    funext v; rw [key, if_neg (fun h' => h h'.1)]

theorem augT_stepB (hI : Inj m a b) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ m) :
    augT F m a b J (J - 1) false =
      if a J = b (J - 1) then
        (((augT F m a b J J false).setFv (a J) 0).setPred (a J) 0).setSucc (a J) 0
      else ((augT F m a b J J false).setSucc (b (J - 1)) (a J + 2)).setPred (a J) (b (J - 1) + 2) := by
  have hfv : ∀ v, (augT F m a b J (J - 1) false).fv v =
      if a J = b (J - 1) ∧ v = a J then 0 else (augT F m a b J J false).fv v := by
    intro v
    rw [augT_fv, augT_fv]
    by_cases h : a J = b (J - 1) ∧ v = a J
    · rw [if_pos h]
      rw [if_neg]
      · rw [if_pos ⟨J - 1, by omega, le_rfl, h.1.symm.trans h.2.symm, by rw [show J - 1 + 1 = J by omega]; exact h.2.symm⟩]
      · rintro ⟨i, hi, h1, h2, h3⟩
        have e1 := hI.ainj _ hi _ hJ (h2.trans h.2)
        have e2 := hI.binj _ hi _ (by omega) (h3.trans (h.2.trans h.1))
        omega
    · rw [if_neg h]
      congr 1
      congr 1
      apply propext
      constructor
      · rintro ⟨i, hi, h1, h2, h3⟩
        refine ⟨i, hi, ?_, h2, h3⟩
        by_contra hc
        have : i = J - 1 := by omega
        subst this
        rw [show J - 1 + 1 = J by omega] at h3
        exact h ⟨h3.trans h2.symm, h3.symm⟩
      · rintro ⟨i, hi, h1, h2, h3⟩; exact ⟨i, hi, by omega, h2, h3⟩
  have hpa : ∀ j ≤ m, (augT F m a b J (J - 1) false).pred (a j) =
      if j = J then newPred m a b J else (augT F m a b J J false).pred (a j) := by
    intro j hj
    rw [augT_pred_a hI _ _ _ hj, augT_pred_a hI _ _ _ hj]
    by_cases h : j = J
    · subst h; rw [if_pos ⟨fun h => by omega, fun _ => le_rfl⟩, if_pos rfl]
    · rw [if_neg h]
      congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h' => by have := h2 h'; omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h' => by have := h2 h'; omega⟩
  have hsb : ∀ j ≤ m, (augT F m a b J (J - 1) false).succ (b j) =
      if j = J - 1 then newSucc m a b (J - 1) else (augT F m a b J J false).succ (b j) := by
    intro j hj
    rw [augT_succ_b hI _ _ _ hj, augT_succ_b hI _ _ _ hj]
    by_cases h : j = J - 1
    · subst h; rw [if_pos (fun _ => le_rfl), if_pos rfl]
    · rw [if_neg h]
      congr 1
      apply propext
      constructor
      · intro h1 h2; have := h1 h2; omega
      · intro h1 h2; have := h1 h2; omega
  have hnp : newPred m a b J = if a J = b (J - 1) then 0 else b (J - 1) + 2 := by
    simp only [newPred, if_neg (show J ≠ 0 by omega)]
    by_cases h : a J = b (J - 1)
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun e => h e.symm), if_neg h]
  have hns : newSucc m a b (J - 1) = if a J = b (J - 1) then 0 else a J + 2 := by
    simp only [newSucc, if_neg (show J - 1 ≠ m by omega), show J - 1 + 1 = J by omega]
  split_ifs with h
  · refine fs_ext ?_ ?_ ?_
    · funext v; rw [hfv]; simp only [setSucc_fv, setPred_fv, setFv_fv, Function.update_apply]
      by_cases hv : v = a J
      · rw [if_pos ⟨h, hv⟩, if_pos hv]
      · rw [if_neg (fun h' => hv h'.2), if_neg hv]
    · refine pred_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
      · rw [hpa j hj]; simp only [setSucc_pred, setPred_pred, setFv_pred, Function.update_apply]
        by_cases hj' : j = J
        · subst hj'; rw [if_pos rfl, if_pos rfl, hnp, if_pos h]
        · rw [if_neg hj', if_neg (fun e => hj' (hI.ainj _ hj _ hJ e))]
      · simp only [setSucc_pred, setPred_pred, setFv_pred, Function.update_apply]
        rw [if_neg (fun e => hv J hJ e.symm), augT_pred_other _ _ _ hv, augT_pred_other _ _ _ hv]
    · refine succ_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
      · rw [hsb j hj]; simp only [setSucc_succ, setPred_succ, setFv_succ, Function.update_apply]
        by_cases hj' : j = J - 1
        · subst hj'; rw [if_pos rfl, hns, if_pos h, if_pos h.symm]
        · rw [if_neg hj', if_neg (fun e => hj' (hI.binj _ hj _ (by omega) (e.trans h)))]
      · simp only [setSucc_succ, setPred_succ, setFv_succ, Function.update_apply]
        rw [if_neg (fun e => hv (J - 1) (by omega) (h ▸ e).symm), augT_succ_other _ _ _ hv,
          augT_succ_other _ _ _ hv]
  · refine fs_ext ?_ ?_ ?_
    · funext v; rw [hfv, if_neg (fun h' => h h'.1)]; rfl
    · refine pred_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
      · rw [hpa j hj]; simp only [setPred_pred, setSucc_pred, Function.update_apply]
        by_cases hj' : j = J
        · subst hj'; rw [if_pos rfl, if_pos rfl, hnp, if_neg h]
        · rw [if_neg hj', if_neg (fun e => hj' (hI.ainj _ hj _ hJ e))]
      · simp only [setPred_pred, setSucc_pred, Function.update_apply]
        rw [if_neg (fun e => hv J hJ e.symm), augT_pred_other _ _ _ hv, augT_pred_other _ _ _ hv]
    · refine succ_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
      · rw [hsb j hj]; simp only [setPred_succ, setSucc_succ, Function.update_apply]
        by_cases hj' : j = J - 1
        · subst hj'; rw [if_pos rfl, if_pos rfl, hns, if_neg h]
        · rw [if_neg hj', if_neg (fun e => hj' (hI.binj _ hj _ (by omega) e))]
      · simp only [setPred_succ, setSucc_succ, Function.update_apply]
        rw [if_neg (fun e => hv (J - 1) (by omega) e.symm), augT_succ_other _ _ _ hv,
          augT_succ_other _ _ _ hv]

theorem augT_src (hI : Inj m a b) :
    augT F m a b 0 0 true = (augT F m a b 0 0 false).setPred (a 0) 1 := by
  refine fs_ext (by funext v; simp only [setPred_fv]; rw [augT_fv, augT_fv]) ?_ ?_
  · refine pred_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
    · rw [augT_pred_a hI _ _ _ hj]; simp only [setPred_pred, Function.update_apply]
      rw [augT_pred_a hI _ _ _ hj]
      by_cases hj' : j = 0
      · subst hj'; rw [if_pos rfl, if_pos (by simp)]; simp [newPred]
      · rw [if_neg (fun e => hj' (hI.ainj _ hj _ (Nat.zero_le _) e))]
        congr 1; apply propext
        exact ⟨fun ⟨_, h2⟩ => ⟨fun h => absurd h hj', h2⟩, fun ⟨_, h2⟩ => ⟨fun _ => by simp, h2⟩⟩
    · simp only [setPred_pred, Function.update_apply]
      rw [if_neg (fun e => hv 0 (Nat.zero_le _) e.symm), augT_pred_other _ _ _ hv,
        augT_pred_other _ _ _ hv]
  · refine succ_eq_of hI _ _ (fun j hj => ?_) (fun v hv => ?_)
    · simp only [setPred_succ]; rw [augT_succ_b hI _ _ _ hj, augT_succ_b hI _ _ _ hj]
    · simp only [setPred_succ]; rw [augT_succ_other _ _ _ hv, augT_succ_other _ _ _ hv]

end

end Flow
end WSL
end


