-- Prove2me | Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85
-- name    : EdgeReconV2_96PV85
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T04:23:08.564472+00:00
-- url     : https://prove2.me/theorems/0659e90d-a509-5e4d-85f2-255b459f79ad
-- title:
--   Core Lean 4 Definitions for Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold S
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valuation** (`ARR-2026-01PYB3Q92196PV85`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/EdgeReconV2.lean` ([AIRR.SCIENCE record `ARR-2026-01PYB3Q92196PV85`](https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valua", AIRR.SCIENCE record ARR-2026-01PYB3Q92196PV85, https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/ (DOI: 10.5281/zenodo.24646463) — src/lean/EdgeReconV2.lean (definitions)

/-!
# End-to-End Lean 4 Mechanization of Kelly's Edge Lemma, Lovász's 1972 Edge
# Reconstruction Theorem (2|E(G)| > C(n, 2) → G ≅ H), Exact Prime Legendre
# p-adic Valuation, and Graph-Level Degree-Excess / Scaled Closure Bounds

Major Revision (v2) of ARR-2026-01PYB3Q92196PV85.
Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden — editor@airr.science)
License: MIT

Standalone zero-Mathlib Lean 4.36.0, compiled with `-DwarningAsError=true`,
zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace EdgeReconV2

/-! ============================================================================
    PILLAR 1: Finite Simple Graphs, Edge Lists, Complements, Permutations S_n,
              Graph Isomorphisms, and Subgraph Embeddings
    ============================================================================ -/

/-- Undirected finite simple graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- All canonical ordered vertex pairs `(u, v)` with `u < v` in `Fin n`. -/
def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u =>
    (List.finRange n).filterMap (fun v =>
      if u.val < v.val then some (u, v) else none))

/-- Canonical duplicate-free edge list of `G : SimpleGraph n`. -/
def graphEdgeList {n : Nat} (G : SimpleGraph n) : List (Fin n × Fin n) :=
  (allPairs n).filter (fun e => G.adj e.1 e.2)

/-- Exact edge count `|E(G)|`. -/
def graphEdgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  (graphEdgeList G).length

/-- Complement graph `Ḡ` (`u ~ v` iff `u ≠ v ∧ ¬ G.adj u v`). -/
def complGraph {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj := fun u v => decide (u ≠ v) && !(G.adj u v)
  symm := fun u v => by
    rw [G.symm u v]
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']
  loopless := fun u => by simp

/-- Edge-deleted graph `G - {a, b}`. -/
def delEdge {n : Nat} (G : SimpleGraph n) (a b : Fin n) : SimpleGraph n where
  adj := fun u v =>
    if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then false else G.adj u v
  symm := fun u v => by
    by_cases h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
    · have h' : (v = a ∧ u = b) ∨ (v = b ∧ u = a) := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      simp [h, h']
    · have h' : ¬ ((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by
        intro hc
        apply h
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      simp [h, h', G.symm u v]
  loopless := fun u => by
    split
    · rfl
    · exact G.loopless u

/-- Subgraph obtained by keeping only edges present in undirected edge list `es`. -/
def edgeListContains {n : Nat} (es : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  es.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

def graphOfEdges {n : Nat} (es : List (Fin n × Fin n)) : SimpleGraph n where
  adj := fun u v => decide (u ≠ v) && edgeListContains es u v
  symm := fun u v => by
    have hany : edgeListContains es u v = edgeListContains es v u := by
      unfold edgeListContains
      induction es with
      | nil => rfl
      | cons e rest ih =>
        simp only [List.any_cons, ih]
        cases (e.1 == u) <;> cases (e.2 == v) <;> cases (e.1 == v) <;> cases (e.2 == u) <;> rfl
    rw [hany]
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']
  loopless := fun u => by simp

/-- Exact bijective permutation on `Fin n` (element of symmetric group `S_n`). -/
structure Perm (n : Nat) where
  fwd : Fin n → Fin n
  inv : Fin n → Fin n
  left_inv : ∀ i, inv (fwd i) = i
  right_inv : ∀ i, fwd (inv i) = i

theorem Perm.fwd_inj {n : Nat} (π : Perm n) {i j : Fin n} (h : π.fwd i = π.fwd j) : i = j := by
  have := congrArg π.inv h
  rw [π.left_inv, π.left_inv] at this
  exact this

def Perm.id (n : Nat) : Perm n where
  fwd := fun i => i
  inv := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def Perm.comp {n : Nat} (τ π : Perm n) : Perm n where
  fwd := fun i => τ.fwd (π.fwd i)
  inv := fun i => π.inv (τ.inv i)
  left_inv := fun i => by rw [τ.left_inv, π.left_inv]
  right_inv := fun i => by rw [π.right_inv, τ.right_inv]

def Perm.symm {n : Nat} (π : Perm n) : Perm n where
  fwd := π.inv
  inv := π.fwd
  left_inv := π.right_inv
  right_inv := π.left_inv

/-- Order-preserving injection `Fin n → Fin (n + 1)` skipping `k : Fin (n + 1)`. -/
def skipFin {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFin_ne {n : Nat} (k : Fin (n + 1)) (i : Fin n) : skipFin k i ≠ k := by
  unfold skipFin
  intro heq
  have hv := congrArg Fin.val heq
  by_cases h : i.val < k.val <;> simp [h] at hv <;> omega

/-- Partial inverse of `skipFin k` on `y ≠ k`. -/
def unskipFin {n : Nat} (k y : Fin (n + 1)) (hy : y ≠ k) : Fin n :=
  if h : y.val < k.val then ⟨y.val, by omega⟩
  else ⟨y.val - 1, by
    have hne : y.val ≠ k.val := fun hv => hy (Fin.ext hv)
    omega⟩

theorem unskipFin_skipFin {n : Nat} (k : Fin (n + 1)) (i : Fin n) :
    unskipFin k (skipFin k i) (skipFin_ne k i) = i := by
  apply Fin.ext
  unfold unskipFin skipFin
  by_cases h : i.val < k.val
  · simp [h]
  · have hnot : ¬ (i.val + 1 < k.val) := by omega
    simp [h, hnot]

theorem skipFin_unskipFin {n : Nat} (k y : Fin (n + 1)) (hy : y ≠ k) :
    skipFin k (unskipFin k y hy) = y := by
  apply Fin.ext
  unfold skipFin unskipFin
  by_cases h : y.val < k.val
  · simp [h]
  · have hne : y.val ≠ k.val := fun hv => hy (Fin.ext hv)
    have hnot : ¬ (y.val - 1 < k.val) := by omega
    simp [h, hnot]; omega

/-- Extend `(k : Fin (n + 1), σ : Perm n)` to `Perm (n + 1)` mapping `n ↦ k`. -/
def extendPerm {n : Nat} (k : Fin (n + 1)) (σ : Perm n) : Perm (n + 1) where
  fwd := fun i =>
    if hi : i.val < n then skipFin k (σ.fwd ⟨i.val, hi⟩) else k
  inv := fun y =>
    if hy : y = k then ⟨n, by omega⟩
    else let j := σ.inv (unskipFin k y hy); ⟨j.val, by omega⟩
  left_inv := fun i => by
    apply Fin.ext
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]
      have hne : skipFin k (σ.fwd ⟨i.val, hi⟩) ≠ k := skipFin_ne k _
      simp only [hne, ↓reduceDIte, unskipFin_skipFin, σ.left_inv]
    · simp only [hi, ↓reduceDIte]
      omega
  right_inv := fun y => by
    by_cases hy : y = k
    · subst hy
      have hnot : ¬ (n < n) := by omega
      simp [hnot]
    · simp only [hy, ↓reduceDIte]
      have hlt : (σ.inv (unskipFin k y hy)).val < n := (σ.inv _).isLt
      simp only [hlt, ↓reduceDIte, Fin.eta, σ.right_inv, skipFin_unskipFin]

/-- Restrict any `π : Perm (n + 1)` to `Perm n` by deleting `n ↦ π.fwd ⟨n, _⟩`. -/
def restrictPerm {n : Nat} (π : Perm (n + 1)) : Perm n :=
  let k := π.fwd ⟨n, by omega⟩
  { fwd := fun i =>
      unskipFin k (π.fwd ⟨i.val, by omega⟩) (fun h => by
        have := π.fwd_inj h
        have hv := congrArg Fin.val this
        have := i.isLt
        dsimp at hv; omega)
    inv := fun j =>
      let x := π.inv (skipFin k j)
      have hx : x.val < n := by
        have hne : x ≠ ⟨n, by omega⟩ := by
          intro hx_eq
          have h1 : π.fwd x = k := by rw [hx_eq]
          rw [π.right_inv] at h1
          exact skipFin_ne k j h1
        have hlt := x.isLt
        have hval_ne : x.val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      ⟨x.val, hx⟩
    left_inv := fun i => by
      apply Fin.ext
      dsimp only
      rw [skipFin_unskipFin, π.left_inv]
    right_inv := fun j => by
      dsimp only
      have hx : (π.inv (skipFin k j)).val < n := by
        have hne : π.inv (skipFin k j) ≠ ⟨n, by omega⟩ := by
          intro hx_eq
          have h1 : π.fwd (π.inv (skipFin k j)) = k := by rw [hx_eq]
          rw [π.right_inv] at h1
          exact skipFin_ne k j h1
        have hlt := (π.inv (skipFin k j)).isLt
        have hval_ne : (π.inv (skipFin k j)).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      have h1 : π.fwd ⟨(π.inv (skipFin k j)).val, by omega⟩ = skipFin k j := by
        have heta : (⟨(π.inv (skipFin k j)).val, by omega⟩ : Fin (n + 1)) = π.inv (skipFin k j) :=
          Fin.ext rfl
        rw [heta, π.right_inv]
      have hcongr : ∀ (y1 y2 : Fin (n + 1)) (h1' : y1 ≠ k) (h2' : y2 ≠ k),
          y1 = y2 → unskipFin k y1 h1' = unskipFin k y2 h2' := by
        intro y1 y2 _ _ heq; subst heq; rfl
      exact (hcongr _ (skipFin k j) _ (skipFin_ne k j) h1).trans (unskipFin_skipFin k j) }

/-- Explicit duplicate-free enumeration of ALL `n!` permutations in `S_n`. -/
def allPerms : (n : Nat) → List (Perm n)
  | 0 => [Perm.id 0]
  | n + 1 => (List.finRange (n + 1)).flatMap (fun k => (allPerms n).map (extendPerm k))

/-- Decidable subgraph embedding predicate: `π` maps every edge of `F` to an edge of `G`. -/
def IsSubgraphEmb {n : Nat} (F G : SimpleGraph n) (π : Perm n) : Bool :=
  (graphEdgeList F).all (fun e => G.adj (π.fwd e.1) (π.fwd e.2))

/-- Decidable graph isomorphism predicate: `π` is an adjacency-preserving bijection `G ≅ H`. -/
def IsGraphIso {n : Nat} (G H : SimpleGraph n) (π : Perm n) : Bool :=
  IsSubgraphEmb G H π && IsSubgraphEmb H G π.symm

/-- Number of labeled embeddings of `F` into `G`: `embCount F G = |{π ∈ S_n : π(F) ⊆ G}|`. -/
def embCount {n : Nat} (F G : SimpleGraph n) : Nat :=
  ((allPerms n).filter (fun π => IsSubgraphEmb F G π)).length

/-- Map an unordered edge `(u, v)` under permutation `π` to its canonical ordered pair. -/
def mapCanonEdge {n : Nat} (π : Perm n) (e : Fin n × Fin n) : Fin n × Fin n :=
  let a := π.fwd e.1
  let b := π.fwd e.2
  if a.val < b.val then (a, b) else (b, a)

/-! ============================================================================
    PILLAR 2: Edge-Deck Isomorphism & Kelly's Edge-Reconstruction Lemma
    ============================================================================ -/

/-- Exact edge-deck isomorphism between `G` and `H`: same edge count and a bijection
    between their edge lists pairing isomorphic edge-deleted cards `G - e ≅ H - φ(e)`. -/
def EdgeDeckIso {n : Nat} (G H : SimpleGraph n) : Prop :=
  ∃ (_hlen : (graphEdgeList G).length = (graphEdgeList H).length)
    (bij : Fin (graphEdgeList G).length → Fin (graphEdgeList H).length)
    (bijInv : Fin (graphEdgeList H).length → Fin (graphEdgeList G).length),
    (∀ i, bijInv (bij i) = i) ∧
    (∀ j, bij (bijInv j) = j) ∧
    (∀ i : Fin (graphEdgeList G).length,
      let eG := (graphEdgeList G).get i
      let eH := (graphEdgeList H).get (bij i)
      ∃ π : Perm n, IsGraphIso (delEdge G eG.1 eG.2) (delEdge H eH.1 eH.2) π = true)

/-! ============================================================================
    PILLAR 3: Lovász's 1972 Edge Reconstruction Theorem
              (2 * |E(G)| > C(n, 2) ∧ EdgeDeckIso G H → G ≅ H)
    ============================================================================ -/

/-- All subsets (sublists) of a list `L`, preserving order. -/
def allSubsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := allSubsets xs
    rest ++ rest.map (fun s => x :: s)

/-- Alternating sign `(-1)^k : Int`. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Exact integer sum of a list of `Int`. -/
def sumIntList : List Int → Int
  | [] => 0
  | x :: xs => x + sumIntList xs

/-! ============================================================================
    PILLAR 4: Exact Legendre p-adic Factorial Valuation (Repaired Proposition 1),
              Graph-Level Handshaking & High-Degree Excess (Repaired C14),
              and Scaled Density-Closure Inequalities (Repaired Table 1 #18)
    ============================================================================ -/

/-- Prime predicate via Euclid's lemma (`p ≥ 2`). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Truncated Legendre sum `L(p, s, R) = ∑_{j=1}^s ⌊R / p^j⌋`. -/
def legendreSum (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, R => legendreSum p s R + R / (p ^ (s + 1))

/-- Factorial `R!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact p-adic valuation of a positive integer `m` (by well-founded recursion on `m`). -/
def padicVal (p : Nat) (hp : 2 ≤ p) (m : Nat) : Nat :=
  if h0 : m = 0 then 0
  else if hd : m % p = 0 then
    have _hlt : m / p < m := Nat.div_lt_self (by omega) (by omega)
    1 + padicVal p hp (m / p)
  else 0
termination_by m

/-- Vertex degree in `SimpleGraph n`. -/
def vertexDeg {n : Nat} (G : SimpleGraph n) (u : Fin n) : Nat :=
  ((List.finRange n).filter (fun v => G.adj u v)).length

/-- Concrete `K_{1,3}` star graph on `Fin 4` (edges `{0,1}, {0,2}, {0,3}`). -/
def graphK13 : SimpleGraph 4 where
  adj := fun u v => (u.val == 0 && v.val != 0) || (v.val == 0 && u.val != 0)
  symm := fun u v => by
    cases (u.val == 0) <;> cases (v.val == 0) <;> cases (u.val != 0) <;> cases (v.val != 0) <;> rfl
  loopless := fun u => by
    cases hu : u.val with
    | zero => rfl
    | succ _ => rfl

/-- Concrete `K_3 ⊔ K_1` triangle + isolated vertex `3` on `Fin 4` (edges `{0,1}, {0,2}, {1,2}`). -/
def graphK3Iso : SimpleGraph 4 where
  adj := fun u v => decide (u ≠ v) && decide (u.val < 3) && decide (v.val < 3)
  symm := fun u v => by
    by_cases h : u = v
    · subst h; rfl
    · have h1 : decide (u ≠ v) = true := decide_eq_true h
      have h2 : decide (v ≠ u) = true := decide_eq_true (Ne.symm h)
      rw [h1, h2, Bool.true_and, Bool.true_and]
      exact Bool.and_comm _ _
  loopless := fun u => by simp

/-- Helper: transposition permutation on `Fin 4`. -/
def swapPerm4 (a b : Fin 4) : Perm 4 where
  fwd := fun i => if i = a then b else if i = b then a else i
  inv := fun i => if i = a then b else if i = b then a else i
  left_inv := fun i => by
    by_cases ha : i = a
    · subst ha
      by_cases hab : i = b
      · subst hab; simp
      · have hba : b ≠ i := Ne.symm hab
        simp [hba]
    · by_cases hb : i = b
      · subst hb; simp [ha]
      · simp [ha, hb]
  right_inv := fun i => by
    by_cases ha : i = a
    · subst ha
      by_cases hab : i = b
      · subst hab; simp
      · have hba : b ≠ i := Ne.symm hab
        simp [hba]
    · by_cases hb : i = b
      · subst hb; simp [ha]
      · simp [ha, hb]

end EdgeReconV2


