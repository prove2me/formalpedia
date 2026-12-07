-- Prove2me | solution 1 for DynOracleConn.gadget_isAcyclic
-- status  : ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-12-07T10:03:02.755228+00:00
-- url     : https://prove2.me/submissions/6f1e9dee-9070-4c31-905b-5bfaa7cd88ba

import Mathlib
import Definitions.hex_62.hex_53.Def_DynOracleConn_Gadget

open DynOracleConn

namespace GadgetAcyclicProof

variable {d : ℕ}

/-! ### Path bookkeeping on the named vertices

The graph `gadget e X` consists of two vertex-disjoint paths
`s, l⁰₀, u, v, r⁰…, l…₁, …` and `l¹₀, u, v, r, l…₁, …` (slot by slot, in the order
`l → u → v → r → l`), plus the isolated vertices `t` and `D`.  For every named vertex we record
its predecessor `lo` and successor `hi` on its path, its position `rk` on the path and the path
it lies on (`lab`, `false` for the path of `s`, `true` for the path of `l¹₀`). -/

/-- Prefix parity `z 0 ⊕ ⋯ ⊕ z (m-1)`. -/
def pre (z : Fin d → Bool) : ℕ → Bool
  | 0 => false
  | m + 1 => xor (pre z m) (if h : m < d then z ⟨m, h⟩ else false)

theorem pre_succ (z : Fin d → Bool) (j : Fin d) : pre z (j.val + 1) = xor (pre z j.val) (z j) := by
  simp [pre, j.isLt]

/-- Predecessor of a vertex on its path. -/
def lo (X : PPHPInst d) : GV d → Option (GV d)
  | .s => none
  | .t => none
  | .l b j => if j.val = 0 then (if b = false then some .s else none)
      else some (.r b ⟨j.val - 1, by have := j.isLt; omega⟩)
  | .u c i => some (.l (xor c (X.2 (X.1 i))) (X.1 i))
  | .v c i => some (.u c i)
  | .r b j => some (.v b (X.1.symm j))

/-- Successor of a vertex on its path. -/
def hi (X : PPHPInst d) : GV d → Option (GV d)
  | .s => if h : 0 < d then some (.l false ⟨0, h⟩) else none
  | .t => none
  | .l b j => some (.u (xor b (X.2 j)) (X.1.symm j))
  | .u c i => some (.v c i)
  | .v c i => some (.r c (X.1 i))
  | .r b j => if h : j.val + 1 < d then some (.l b ⟨j.val + 1, h⟩) else none

/-- Position on the path. -/
def rk (X : PPHPInst d) : GV d → ℕ
  | .s => 0
  | .t => 0
  | .l _ j => 4 * j.val + 1
  | .u _ i => 4 * (X.1 i).val + 2
  | .v _ i => 4 * (X.1 i).val + 3
  | .r _ j => 4 * j.val + 4

/-- Which of the two paths a vertex lies on. -/
def lab (X : PPHPInst d) : GV d → Bool
  | .s => false
  | .t => false
  | .l b j => xor b (pre X.2 j.val)
  | .u c i => xor c (pre X.2 ((X.1 i).val + 1))
  | .v c i => xor c (pre X.2 ((X.1 i).val + 1))
  | .r b j => xor b (pre X.2 (j.val + 1))

/-! ### Edges versus `lo` / `hi` -/

theorem edge_hi_lo (X : PPHPInst d) {p : GV d × GV d} (hp : p ∈ gadgetEdges X) :
    hi X p.1 = some p.2 ∧ lo X p.2 = some p.1 := by
  simp only [gadgetEdges, fixedEdges, variableEdges, List.mem_append, List.mem_flatMap,
    List.mem_finRange, true_and] at hp
  rcases hp with ((h1 | ⟨j, h2⟩) | ⟨i, h3⟩) | ⟨i, h4⟩
  · by_cases hd : 0 < d
    · rw [dif_pos hd, List.mem_singleton] at h1
      subst h1
      simp [hi, lo, hd]
    · rw [dif_neg hd] at h1
      simp at h1
  · by_cases hj : j.val + 1 < d
    · rw [dif_pos hj] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> simp [hi, lo, hj]
    · rw [dif_neg hj] at h2
      simp at h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl <;> simp [hi, lo]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl | rfl | rfl <;> cases hz : X.2 (X.1 i) <;> simp [hi, lo, hz]

theorem mem_s (X : PPHPInst d) (j : Fin d) (h : j.val = 0) :
    ((GV.s : GV d), GV.l false j) ∈ gadgetEdges X := by
  have hd : 0 < d := by have := j.isLt; omega
  have hj : j = ⟨0, hd⟩ := Fin.ext h
  subst hj
  simp only [gadgetEdges, fixedEdges, List.mem_append]
  left; left; left
  rw [dif_pos hd]
  simp

theorem mem_rl (X : PPHPInst d) (b : Bool) (j j' : Fin d) (h : j'.val = j.val + 1) :
    ((GV.r b j : GV d), GV.l b j') ∈ gadgetEdges X := by
  have h' : j.val + 1 < d := h ▸ j'.isLt
  have hj : j' = ⟨j.val + 1, h'⟩ := Fin.ext h
  subst hj
  simp only [gadgetEdges, fixedEdges, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and]
  left; left; right
  refine ⟨j, ?_⟩
  rw [dif_pos h']
  cases b <;> simp

theorem mem_uv (X : PPHPInst d) (b : Bool) (i : Fin d) :
    ((GV.u b i : GV d), GV.v b i) ∈ gadgetEdges X := by
  simp only [gadgetEdges, fixedEdges, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and]
  left; right
  exact ⟨i, by cases b <;> simp⟩

theorem mem_lu (X : PPHPInst d) (b c : Bool) (i : Fin d) (h : xor b (X.2 (X.1 i)) = c) :
    ((GV.l b (X.1 i) : GV d), GV.u c i) ∈ gadgetEdges X := by
  subst h
  simp only [gadgetEdges, variableEdges, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and]
  right
  exact ⟨i, by cases b <;> simp⟩

theorem mem_vr (X : PPHPInst d) (b : Bool) (i j : Fin d) (h : X.1 i = j) :
    ((GV.v b i : GV d), GV.r b j) ∈ gadgetEdges X := by
  subst h
  simp only [gadgetEdges, variableEdges, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and]
  right
  exact ⟨i, by cases b <;> simp⟩

theorem lo_edge (X : PPHPInst d) {x y : GV d} (h : lo X x = some y) : (y, x) ∈ gadgetEdges X := by
  cases x with
  | s => simp [lo] at h
  | t => simp [lo] at h
  | l b j =>
    by_cases h0 : j.val = 0
    · cases b
      · simp [lo, h0] at h
        subst h
        exact mem_s X j h0
      · simp [lo, h0] at h
    · simp [lo, h0] at h
      subst h
      exact mem_rl X b _ j (by simp; omega)
  | u c i =>
    simp [lo] at h
    subst h
    exact mem_lu X _ c i (by cases c <;> cases X.2 (X.1 i) <;> rfl)
  | v c i =>
    simp [lo] at h
    subst h
    exact mem_uv X c i
  | r b j =>
    simp [lo] at h
    subst h
    exact mem_vr X b _ j (by simp)

theorem lo_facts (X : PPHPInst d) {x y : GV d} (h : lo X x = some y) :
    rk X y + 1 = rk X x ∧ lab X y = lab X x := by
  cases x with
  | s => simp [lo] at h
  | t => simp [lo] at h
  | l b j =>
    by_cases h0 : j.val = 0
    · cases b
      · simp [lo, h0] at h
        subst h
        simp [rk, lab, h0, pre]
      · simp [lo, h0] at h
    · simp [lo, h0] at h
      subst h
      have h1 : j.val - 1 + 1 = j.val := by omega
      refine ⟨?_, ?_⟩
      · simp only [rk]; omega
      · simp only [lab, h1]
  | u c i =>
    simp [lo] at h
    subst h
    refine ⟨by simp [rk], ?_⟩
    simp only [lab, pre_succ]
    cases c <;> cases X.2 (X.1 i) <;> simp
  | v c i =>
    simp [lo] at h
    subst h
    simp [rk, lab]
  | r b j =>
    simp [lo] at h
    subst h
    simp [rk, lab]

theorem lo_none (X : PPHPInst d) {x : GV d} (h : lo X x = none) :
    x = GV.s ∨ x = GV.t ∨ ∃ h' : 0 < d, x = GV.l true ⟨0, h'⟩ := by
  cases x with
  | s => exact Or.inl rfl
  | t => exact Or.inr (Or.inl rfl)
  | l b j =>
    by_cases h0 : j.val = 0
    · cases b
      · simp [lo, h0] at h
      · exact Or.inr (Or.inr ⟨by have := j.isLt; omega, by congr 1; exact Fin.ext h0⟩)
    · simp [lo, h0] at h
  | u c i => simp [lo] at h
  | v c i => simp [lo] at h
  | r b j => simp [lo] at h

theorem lo_ne_t (X : PPHPInst d) {x y : GV d} (h : lo X x = some y) : y ≠ GV.t := by
  rintro rfl
  cases x with
  | s => simp [lo] at h
  | t => simp [lo] at h
  | l b j =>
    by_cases h0 : j.val = 0
    · cases b <;> simp [lo, h0] at h
    · simp [lo, h0] at h
  | u c i => simp [lo] at h
  | v c i => simp [lo] at h
  | r b j => simp [lo] at h

/-! ### A rank criterion for acyclicity -/

theorem acyclic_of_rank {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (hne : ∀ a b, G.Adj a b → f a ≠ f b)
    (huniq : ∀ a b c, G.Adj a b → G.Adj a c → f b < f a → f c < f a → b = c) :
    G.IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image f ⟨v, by simp⟩
  have hw' : w ∈ c.support := List.mem_toFinset.mp hw
  have hc' : (c.rotate w hw').IsCycle := (SimpleGraph.Walk.isCycle_rotate hw').mpr hc
  have hle : ∀ x ∈ (c.rotate w hw').support, f x ≤ f w := fun x hx =>
    hmax x (List.mem_toFinset.mpr ((c.mem_support_rotate_iff w hw').mp hx))
  have hnil := hc'.not_nil
  have h1 : G.Adj w (c.rotate w hw').snd := (c.rotate w hw').adj_snd hnil
  have h2 : G.Adj w (c.rotate w hw').penultimate := ((c.rotate w hw').adj_penultimate hnil).symm
  have h1' : f (c.rotate w hw').snd < f w :=
    lt_of_le_of_ne (hle _ ((c.rotate w hw').getVert_mem_support 1)) (hne _ _ h1).symm
  have h2' : f (c.rotate w hw').penultimate < f w :=
    lt_of_le_of_ne (hle _ ((c.rotate w hw').getVert_mem_support _)) (hne _ _ h2).symm
  exact hc'.snd_ne_penultimate (huniq _ _ _ h1 h2 h1' h2')

/-! ### Transfer to `Fin n` -/

variable {n : ℕ}

theorem gadget_adj (e : GV d ↪ Fin n) (X : PPHPInst d) {a b : Fin n}
    (h : (gadget e X).Adj a b) :
    ∃ x y, a = e x ∧ b = e y ∧ ((x, y) ∈ gadgetEdges X ∨ (y, x) ∈ gadgetEdges X) := by
  simp only [gadget, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq] at h
  obtain ⟨⟨p, hp, hpe⟩, -⟩ := h
  rcases Sym2.eq_iff.mp hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p.1, p.2, rfl, rfl, Or.inl hp⟩
  · exact ⟨p.2, p.1, rfl, rfl, Or.inr hp⟩

theorem gadget_adj_of_lo (e : GV d ↪ Fin n) (X : PPHPInst d) {x y : GV d}
    (h : lo X x = some y) : (gadget e X).Adj (e y) (e x) := by
  have hne : y ≠ x := by
    intro hyx
    have := (lo_facts X h).1
    rw [hyx] at this
    omega
  simp only [gadget, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq]
  exact ⟨⟨(y, x), lo_edge X h, rfl⟩, e.injective.ne hne⟩

/-- Adjacency in `gadget e X`, oriented along the path: one end is the predecessor of the other. -/
theorem gadget_adj_lo (e : GV d ↪ Fin n) (X : PPHPInst d) {a b : Fin n}
    (h : (gadget e X).Adj a b) :
    ∃ x y, ((a = e x ∧ b = e y) ∨ (a = e y ∧ b = e x)) ∧ lo X y = some x ∧ hi X x = some y := by
  obtain ⟨x, y, rfl, rfl, hxy | hyx⟩ := gadget_adj e X h
  · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, (edge_hi_lo X hxy).2, (edge_hi_lo X hxy).1⟩
  · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, (edge_hi_lo X hyx).2, (edge_hi_lo X hyx).1⟩

theorem deg_le (e : GV d ↪ Fin n) (X : PPHPInst d) (a : Fin n) :
    ((gadget e X).neighborSet a).ncard ≤ 2 := by
  classical
  set A : Set (Fin n) := {w | ∃ x y, a = e x ∧ w = e y ∧ lo X x = some y} with hA
  set B : Set (Fin n) := {w | ∃ x y, a = e x ∧ w = e y ∧ hi X x = some y} with hB
  have hsub : (gadget e X).neighborSet a ⊆ A ∪ B := by
    intro w hw
    rw [SimpleGraph.mem_neighborSet] at hw
    obtain ⟨x, y, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hlo, hhi⟩ := gadget_adj_lo e X hw
    · exact Or.inr ⟨x, y, rfl, rfl, hhi⟩
    · exact Or.inl ⟨y, x, rfl, rfl, hlo⟩
  have hAle : A.ncard ≤ 1 := by
    rw [Set.ncard_le_one_iff]
    rintro w₁ w₂ ⟨x₁, y₁, rfl, rfl, h₁⟩ ⟨x₂, y₂, hx, rfl, h₂⟩
    rw [e.injective hx] at h₁
    rw [h₁] at h₂
    cases h₂
    rfl
  have hBle : B.ncard ≤ 1 := by
    rw [Set.ncard_le_one_iff]
    rintro w₁ w₂ ⟨x₁, y₁, rfl, rfl, h₁⟩ ⟨x₂, y₂, hx, rfl, h₂⟩
    rw [e.injective hx] at h₁
    rw [h₁] at h₂
    cases h₂
    rfl
  calc ((gadget e X).neighborSet a).ncard ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ 2 := by omega

theorem gadget_acyclic (e : GV d ↪ Fin n) (X : PPHPInst d) : (gadget e X).IsAcyclic := by
  classical
  let f : Fin n → ℕ := Function.extend e (rk X) (fun _ => 0)
  have hf : ∀ x, f (e x) = rk X x := fun x => e.injective.extend_apply _ _ x
  refine acyclic_of_rank _ f ?_ ?_
  · intro a b hab
    obtain ⟨x, y, hxy, hlo, -⟩ := gadget_adj_lo e X hab
    have := (lo_facts X hlo).1
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hf, hf] <;> omega
  · intro a b c hab hac hb hc
    obtain ⟨x, y, hxy, hlo, -⟩ := gadget_adj_lo e X hab
    obtain ⟨x', y', hxy', hlo', -⟩ := gadget_adj_lo e X hac
    have r1 := (lo_facts X hlo).1
    have r2 := (lo_facts X hlo').1
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hf, hf] at hb; omega
    · rcases hxy' with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
      · rw [hf, hf] at hc
        have := e.injective hx
        subst this
        omega
      · have := e.injective hx
        subst this
        rw [hlo] at hlo'
        cases hlo'
        rfl

theorem t_isolated (e : GV d ↪ Fin n) (X : PPHPInst d) (w : Fin n) :
    ¬ (gadget e X).Adj (e GV.t) w := by
  intro h
  obtain ⟨x, y, hxy, hlo, hhi⟩ := gadget_adj_lo e X h
  rcases hxy with ⟨hx, -⟩ | ⟨hy, -⟩
  · rw [← e.injective hx] at hhi
    simp [hi] at hhi
  · rw [← e.injective hy] at hlo
    simp [lo] at hlo

theorem outside_isolated (e : GV d ↪ Fin n) (X : PPHPInst d) (a : Fin n) (ha : a ∉ Set.range e)
    (w : Fin n) : ¬ (gadget e X).Adj a w := by
  intro h
  obtain ⟨x, y, rfl, -, -⟩ := gadget_adj e X h
  exact ha ⟨x, rfl⟩

theorem reach_lab (e : GV d ↪ Fin n) (X : PPHPInst d) {a b : Fin n}
    (h : (gadget e X).Reachable a b) :
    Function.extend e (lab X) (fun _ => false) a = Function.extend e (lab X) (fun _ => false) b := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    rw [← ih]
    obtain ⟨x, y, hxy, hlo, -⟩ := gadget_adj_lo e X hadj
    have := (lo_facts X hlo).2
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [e.injective.extend_apply] <;> simp [this]

theorem reach (e : GV d ↪ Fin n) (X : PPHPInst d) (h : 0 < d) :
    ∀ k, ∀ x : GV d, rk X x = k → x ≠ GV.t →
      (gadget e X).Reachable (e GV.s) (e x) ∨
        (gadget e X).Reachable (e (GV.l true ⟨0, h⟩)) (e x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hk hxt
    cases hlo : lo X x with
    | none =>
      rcases lo_none X hlo with rfl | rfl | ⟨h', rfl⟩
      · exact Or.inl (SimpleGraph.Reachable.refl _)
      · exact absurd rfl hxt
      · exact Or.inr (SimpleGraph.Reachable.refl _)
    | some y =>
      have hr := (lo_facts X hlo).1
      have hadj := gadget_adj_of_lo e X hlo
      rcases ih (rk X y) (by omega) y rfl (lo_ne_t X hlo) with h1 | h1
      · exact Or.inl (h1.trans hadj.reachable)
      · exact Or.inr (h1.trans hadj.reachable)

theorem not_reach (e : GV d ↪ Fin n) (X : PPHPInst d) (h : 0 < d) :
    ¬ (gadget e X).Reachable (e GV.s) (e (GV.l true ⟨0, h⟩)) := by
  intro hr
  have := reach_lab e X hr
  simp only [e.injective.extend_apply] at this
  simp [lab, pre] at this

theorem withT_acyclic (e : GV d ↪ Fin n) (X : PPHPInst d) (i : Fin d) :
    (withT e X i).IsAcyclic := by
  show (gadget e X ⊔ SimpleGraph.edge (e GV.t) (e (GV.v false i))).IsAcyclic
  refine SimpleGraph.IsAcyclic.sup_edge_of_not_reachable ?_ (gadget_acyclic e X)
  rintro ⟨p⟩
  by_cases hn : p.Nil
  · have := e.injective hn.eq
    cases this
  · exact t_isolated e X _ (p.adj_snd hn)

end GadgetAcyclicProof

theorem solution {n d : ℕ} (e : GV d ↪ Fin n) (X : PPHPInst d) :
    (∀ a : Fin n, ((gadget e X).neighborSet a).ncard ≤ 2) ∧
    (gadget e X).IsAcyclic ∧
    (∀ w : Fin n, ¬ (gadget e X).Adj (e GV.t) w) ∧
    (∀ a : Fin n, a ∉ Set.range e → ∀ w : Fin n, ¬ (gadget e X).Adj a w) ∧
    (∀ h : 0 < d, ¬ (gadget e X).Reachable (e GV.s) (e (GV.l true ⟨0, h⟩)) ∧
      ∀ x : GV d, x ≠ GV.t →
        (gadget e X).Reachable (e GV.s) (e x) ∨ (gadget e X).Reachable (e (GV.l true ⟨0, h⟩)) (e x)) ∧
    (∀ i : Fin d, (withT e X i).IsAcyclic) :=
  ⟨GadgetAcyclicProof.deg_le e X,
   GadgetAcyclicProof.gadget_acyclic e X,
   GadgetAcyclicProof.t_isolated e X,
   GadgetAcyclicProof.outside_isolated e X,
   fun h => ⟨GadgetAcyclicProof.not_reach e X h,
     fun x hx => GadgetAcyclicProof.reach e X h _ x rfl hx⟩,
   GadgetAcyclicProof.withT_acyclic e X⟩
