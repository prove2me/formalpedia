-- Prove2me | Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
-- name    : NevoPeevaHallEngine_8Y9A8P
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T03:50:28.834976+00:00
-- url     : https://prove2.me/theorems/61fafe8f-3443-5c14-a85e-e55626c984b2
-- title:
--   Core Lean 4 Definitions for Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Pe
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine** (`ARR-2026-2JG3PCPJ9X8Y9A8P`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/NevoPeevaHallEngine.lean` ([AIRR.SCIENCE record `ARR-2026-2JG3PCPJ9X8Y9A8P`](https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean (definitions)

/-
  NevoPeevaHallEngine.lean
  Standalone zero-import Lean 4.36.0 constructive mechanization for
  ARR-2026-2JG3PCPJ9X8Y9A8P v2:
    1. Real arbitrary-finite-graph combinatorics (SimpleGraph n, IsIndep,
       neighbor, IsGapFree, complement, graphJoin, hallDefect L_G).
    2. Full arbitrary-graph proofs of:
       - Gap-free <-> C4-free complement (Theorem 2.1)
       - Graph join preserves gap-freeness (Theorem 2.1b)
       - Independent-set meet/join closure & Hall-defect inequality (Lemma 2, Theorem 2.2)
       - Global minimizer intersection closure & Lemma 7 contraction bound (Theorem 2.3)
       - Full arbitrary-graph Internalization Theorem (Lemma 3, Theorem 2.4)
       - Local submodularity of Hall defect on 2^z (Lemma 6 input, Theorem 2.5)
       - Gap-free non-isolated component diameter <= 3 & Tutte-Berge parity sandwich (Lemma 12 core, Theorem 2.6)
       - Flag-no-square min-degree double-counting bound n >= 2d + 1 & 5-cycle parity rigidity (Theorem 3.1 core)
       - Nevo-Peeva regularity consequences (E != empty -> R >= 2) & single-vertex Takayama weight saturation (Theorem 2.7 & Prop 4.3)
  Constraints: zero external imports, zero sorry, zero warnings, zero Classical.choice.
-/

set_option autoImplicit false

namespace NevoPeevaHallEngine

/-! ### 1. Finite simple graphs, Boolean subsets, and exact integer sums -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

/-- Computable existential quantifier over `Fin n`. -/
def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p ⟨k, Nat.lt_succ_self k⟩ || anyFin k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Open neighborhood indicator `N_G(X)`. -/
def neighbor {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool) (v : Fin n) : Bool :=
  anyFin n (fun u => X u && G.adj u v)

/-- Subset relation on Boolean indicators. -/
def SubSet {n : Nat} (A B : Fin n → Bool) : Prop :=
  ∀ v : Fin n, A v = true → B v = true

/-- Independence predicate on `Fin n → Bool`. -/
def IsIndep {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, X u = true → X v = true → G.adj u v = false

/-- Exact integer sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

/-- Normalized Hall-defect contribution of vertex `v` for subset `Z`. -/
def hallContrib {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat) (Z : Fin n → Bool) (v : Fin n) : Int :=
  (cond (neighbor G Z v) (a v : Int) 0) - (cond (Z v) (a v : Int) 0)

/-- Weighted Hall defect `L_G(Z) = a(N_G(Z)) - a(Z)`. -/
def hallDefect {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat) (Z : Fin n → Bool) : Int :=
  finSum n (hallContrib G a Z)

/-! ### 2. Theorem 2.1: Gap-freeness, C4-free complement, and graph join -/

/-- A graph is gap-free iff it contains no induced `2K_2`. -/
def IsGapFree {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u1 v1 u2 v2 : Fin n,
    G.adj u1 v1 = true →
    G.adj u2 v2 = true →
    u1 ≠ u2 → u1 ≠ v2 → v1 ≠ u2 → v1 ≠ v2 →
    G.adj u1 u2 = true ∨ G.adj u1 v2 = true ∨ G.adj v1 u2 = true ∨ G.adj v1 v2 = true

/-- A graph has no induced 4-cycle `C_4`. -/
def HasNoInducedC4 {n : Nat} (H : SimpleGraph n) : Prop :=
  ∀ a b c d : Fin n,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    H.adj a b = true → H.adj b c = true → H.adj c d = true → H.adj d a = true →
    H.adj a c = true ∨ H.adj b d = true

/-- Complement of a finite simple graph. -/
def complement {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := cond (u == v) false (!(G.adj u v))
  symm u v := by
    if h : u = v then
      subst h; simp
    else
      have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      rw [h1, h2, G.symm u v]
  loopless u := by
    have h : (u == u) = true := beq_self_eq_true u
    rw [h]; rfl

/-- Graph join `G1 * G2`: every vertex of `G1` is adjacent to every vertex of `G2`. -/
def graphJoin {n1 n2 : Nat} (G1 : SimpleGraph n1) (G2 : SimpleGraph n2) : SimpleGraph (n1 + n2) where
  adj u v :=
    if hu : u.val < n1 then
      if hv : v.val < n1 then G1.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else true
    else
      if hv : v.val < n1 then true
      else G2.adj ⟨u.val - n1, by omega⟩ ⟨v.val - n1, by omega⟩
  symm u v := by
    if hu : u.val < n1 then
      if hv : v.val < n1 then
        simp [hu, hv, G1.symm]
      else
        simp [hu, hv]
    else
      if hv : v.val < n1 then
        simp [hu, hv]
      else
        simp only [hu, hv, dite_false]
        exact G2.symm ⟨u.val - n1, by omega⟩ ⟨v.val - n1, by omega⟩
  loopless u := by
    if hu : u.val < n1 then
      simp [hu, G1.loopless]
    else
      simp only [hu, dite_false]
      exact G2.loopless ⟨u.val - n1, by omega⟩

/-! ### 3. Theorem 2.2: Independent-Set Meet/Join & Hall-Defect Inequality (Lemma 2) -/

/-- `X ∧ Y = X ∩ Y`. -/
def indepMeet {n : Nat} (X Y : Fin n → Bool) (v : Fin n) : Bool :=
  X v && Y v

/-- `X ∨_G Y = (X \ N_G(Y)) ∪ (Y \ N_G(X))`. -/
def indepJoin {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) (v : Fin n) : Bool :=
  (X v && !(neighbor G Y v)) || (Y v && !(neighbor G X v))

/-! ### 4. Theorem 2.3: Global Minimizer Closure & Lemma 7 Order-Contraction Inequality -/

/-- `K0` is a global minimizer of `L_G` with value `μ`. -/
def IsGlobalMinimizer {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat)
    (K0 : Fin n → Bool) (μ : Int) : Prop :=
  IsIndep G K0 ∧ hallDefect G a K0 = μ ∧ ∀ Z : Fin n → Bool, IsIndep G Z → μ ≤ hallDefect G a Z

/-! ### 5. Theorem 2.4: Full Arbitrary-Graph Internalization Theorem (Lemma 3) -/

/-- An independent set `z` is exact at level `c` if `L_G(z) = c` and `λ_G(z) = c`. -/
def IsExactAt {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat) (c : Int) (z : Fin n → Bool) : Prop :=
  IsIndep G z ∧ hallDefect G a z = c ∧
  ∀ Z : Fin n → Bool, IsIndep G Z → SubSet z Z → c ≤ hallDefect G a Z

/-- `J = z \ N_G(W)` and `T = W \ N_G[z]`. -/
def internalComplement {n : Nat} (G : SimpleGraph n) (z W : Fin n → Bool) (v : Fin n) : Bool :=
  z v && !(neighbor G W v)

def residualPart {n : Nat} (G : SimpleGraph n) (z W : Fin n → Bool) (v : Fin n) : Bool :=
  W v && !(z v) && !(neighbor G z v)

/-! ### 6. Theorem 2.5: Local Submodularity of Hall Defect on `2^z` (Lemma 6 input) -/

/-- Set union on Boolean indicators. -/
def setUnion {n : Nat} (X Y : Fin n → Bool) (v : Fin n) : Bool := X v || Y v

/-! ### 7. Theorem 2.6: Gap-Free Edge-Component Connectivity & Tutte-Berge Parity (Lemma 12) -/

/-- Two vertices `x, y` lie at graph distance `≤ 3` in `G`. -/
def DistLeThree {n : Nat} (G : SimpleGraph n) (x y : Fin n) : Prop :=
  x = y ∨ G.adj x y = true ∨
  (∃ w : Fin n, G.adj x w = true ∧ G.adj w y = true) ∨
  (∃ w1 w2 : Fin n, G.adj x w1 = true ∧ G.adj w1 w2 = true ∧ G.adj w2 y = true)

/-! ### 8. Theorem 3.1 Core: Flag-No-Square Min-Degree Bound `n ≥ 2d + 1` & 5-Cycle Rigidity -/

/-! ### 9. Theorem 2.7 & Proposition 4.3: Regularity Consequences & Takayama Weight Saturation -/

/-- Exact Nevo-Peeva regularity formula `reg_K I(G)^q = max(2q, R + q - 1)` for `R ≥ 2, q ≥ 1`. -/
def regPow (R q : Nat) : Nat := max (2 * q) (R + q - 1)

/-- Single-vertex weight vector `a(v) = if v == v0 then w else 0`. -/
def singleWeight {n : Nat} (v0 : Fin n) (w : Nat) (v : Fin n) : Nat :=
  cond (v == v0) w 0

end NevoPeevaHallEngine

/-! ### Mandatory 100% Public-Theorem Axiom Audit -/


