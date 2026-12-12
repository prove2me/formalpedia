-- Prove2me | Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
-- name    : UnconditionalPebblingCore_8EJRFV
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T15:53:39.651989+00:00
-- url     : https://prove2.me/theorems/c1db2df5-1c39-5ac2-a082-22e356afdcc8
-- title:
--   Core Lean 4 Definitions for Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/UnconditionalPebblingCore.lean` ([AIRR.SCIENCE record `ARR-2026-59118F8JZ78EJRFV`](https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean (definitions)

/-
  UnconditionalPebblingCore.lean
  Standalone Mathlib-free constructive Lean 4.36.0 formalization for Frontier F25
  (ARR-2026-59118F8JZ78EJRFV):
    "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries,
     and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths"
  Author: Lluis Eriksson (editor@airr.science)

  Identifier mapping to manuscript sections (Table 1):
    - Section 2 (`one_edge_clear_of_not_dvd3`, `triangle_clear_ge_4`): Lemmas 2.1-2.2
    - Section 3 (`domino_walk_chain`, `theorem_1_1_*`): Lemma 2.3, Lemma 3.1, Theorem 1.1
    - Section 4 (`lemma_4_1_*`, `prop_4_2_*`, `pebStep_from_oneTwo`): Lemma 4.1, Proposition 4.2
    - Section 5 (`prop_4_3_*`): Proposition 4.3 (dense complete split benchmark)
    - Section 6 (`theorem_1_2_*`, `firstPos_*`): Theorem 1.2 (infinite path P_k breakdown)

  Zero Mathlib, zero sorry, zero Classical.choice, zero warnings under `-DwarningAsError=true`.
-/

namespace UnconditionalPebbling

/-! ## Section 1. Finite Sums and General Graph Pebbling Framework -/

def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

/-- A finite simple graph on vertex set `{0, ..., n - 1}`. -/
structure SimpleGraph (n : Nat) where
  adj : Nat → Nat → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- Pebble configuration on `{0, ..., n - 1}` (values outside `< n` are ignored). -/
abbrev Config := Nat → Nat

def total (n : Nat) (c : Config) : Nat := natSum n c

def moveCfg (c : Config) (u v : Nat) : Config :=
  fun i => if i = u then c u - 2 else if i = v then c v + 1 else c i

/-- A single valid graph pebbling step along edge `u ~ v`. -/
structure PebStep {n : Nat} (G : SimpleGraph n) (c c' : Config) where
  u : Nat
  v : Nat
  hu : u < n
  hv : v < n
  hadj : G.adj u v
  hge : 2 ≤ c u
  heq : ∀ i, i < n → c' i = moveCfg c u v i

/-- Finite sequence of pebbling steps (reflexive-transitive closure). -/
inductive PebReach {n : Nat} (G : SimpleGraph n) : Config → Config → Prop
  | refl (c : Config) : PebReach G c c
  | step {c1 c2 c3 : Config} : PebStep G c1 c2 → PebReach G c2 c3 → PebReach G c1 c3

def pebStep_of_move {n : Nat} {G : SimpleGraph n} {c : Config} {u v : Nat}
    (hu : u < n) (hv : v < n) (hadj : G.adj u v) (hge : 2 ≤ c u) :
    PebStep G c (moveCfg c u v) :=
  ⟨u, v, hu, hv, hadj, hge, fun _ _ => rfl⟩

/-- All pebbles are concentrated on a single vertex `z < n` (support size ≤ 1, positive total). -/
def IsStackedAt (n : Nat) (c : Config) (z : Nat) : Prop :=
  z < n ∧ 1 ≤ c z ∧ ∀ i, i < n → i ≠ z → c i = 0

def IsStacked (n : Nat) (c : Config) : Prop :=
  ∃ z, IsStackedAt n c z

/-- Cleared configuration: total number of remaining pebbles is exactly 1. -/
def IsCleared (n : Nat) (c : Config) : Prop :=
  total n c = 1

/-! ## Section 2. Universal 1-Edge Mod-3 & Triangle Stack Clearing Lemmas -/

/-- Exact configuration concentrated at vertex `z` with `m` pebbles. -/
def singleCfg (z m : Nat) : Config := fun i => if i = z then m else 0

/-! ## Section 3. Theorem 1.1 — Cone-Cluster Clearing, `C_m^2` 2-Gap Bound, and `K_1 ∨ P_m^2` Boundary -/

/-- Exact domino sweep along a vertex-disjoint path `p` where `u` holds `≥ 2` pebbles
    and every vertex in `p` holds `1` pebble, ending with `2` pebbles at the last vertex
    of `p` and `0` on all earlier vertices of `p` (`u` decreases by `2`). -/
def AllDistinct : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → y ≠ x) ∧ AllDistinct xs

def IsValidPath {n : Nat} (G : SimpleGraph n) : Nat → List Nat → Prop
  | _, [] => True
  | u, x :: xs => x < n ∧ G.adj u x ∧ IsValidPath G x xs

def clearList (c : Config) (L : List Nat) : Config :=
  fun i => if i ∈ L then 0 else c i

def memNat : Nat → List Nat → Bool
  | _, [] => false
  | x, y :: ys => if x = y then true else memNat x ys

/-! ## Section 4. Lemma 4.1 & Proposition 4.2 — Constructive Independence Obstruction & 1-2 Path Extraction -/

/-- The 2-1 independent-set potential `W_I(c) = ∑_{i < n} (if I i then 1 else 2) * c i`. -/
def indepWeight (n : Nat) (I : Nat → Bool) (c : Config) : Nat :=
  natSum n (fun i => (if I i then 1 else 2) * c i)

/-- Parity-augmented potential `W_I(c) + 3 * E_I(c)` where `E_I(c) = |{u ∈ I : c(u) is even}|`.
    Every move `I → V \ I` preserves parity (`ΔE_I = 0`) and `W_I` (`ΔW_I = 0`);
    every move `V \ I → I` satisfies `ΔE_I ≤ +1` and `ΔW_I = -3`;
    every move `V \ I → V \ I` satisfies `ΔE_I = 0` and `ΔW_I = -2`.
    Hence `W_I(c) + 3 * E_I(c)` is monotone non-increasing along every pebbling sequence. -/
def evenInI (n : Nat) (I : Nat → Bool) (c : Config) : Nat :=
  natSum n (fun i => if I i = true ∧ c i % 2 = 0 then 1 else 0)

/-- **Lemma 4.1 / Proposition 4.2(b) (1-2 State Path Extraction):**
    Starting from the `(2 at v0, 1 everywhere else)` configuration `startCfg n v0` of size `n + 1`,
    any sequence of pebbling steps reaching a stacked configuration MUST trace a Hamiltonian path
    of `G` starting at `v0` (visiting every vertex of `{0, ..., n - 1}` once)! -/
def IsOneTwoState (n : Nat) (c : Config) (cur : Nat) : Prop :=
  cur < n ∧ c cur = 2 ∧ ∀ i, i < n → i ≠ cur → c i ≤ 1

/-! ## Section 5. Proposition 4.3 — Complete Split Graph `S_{a,b}` Arithmetic & Dichotomy Core -/

/-! ## Section 6. Theorem 1.2 — Infinite Level-Wise ASH Refutation on Paths `P_k` (`k ≥ 4`) -/

/-- Path graph `P_k` on `{0, ..., k - 1}` with edges `i ~ (i + 1)`. -/
def pathGraph (k : Nat) : SimpleGraph k where
  adj u v := (u + 1 = v) ∨ (v + 1 = u)
  symm _ _ h := Or.elim h Or.inr Or.inl
  loopless _ h := by omega

/-- Exact bipartite mod-3 invariant `I(c) = ∑ (if i % 2 = 0 then 1 else 2) * c i` on `P_k`. -/
def bipMod3 (k : Nat) (c : Config) : Nat :=
  natSum k (fun i => (if i % 2 = 0 then 1 else 2) * c i)

/-- Exact scaled left-potential `Φ0(k, c) = ∑_{i=0}^{k-1} 2^(k - 1 - i) * c(i)` on `P_k`.
    Moving LEFT (`i+1 → i`) conserves `Φ0` exactly; moving RIGHT (`i → i+1`) drops `Φ0`
    by `3 * 2^(k - 2 - i)`! -/
def phi0Scaled (k : Nat) (c : Config) : Nat :=
  natSum k (fun i => 2 ^ (k - 1 - i) * c i)

/-- Prefix-emptiness monotone invariant on `P_k`: letting `firstPos k c` be the smallest
    occupied index `< k`, the quantity `phi0Scaled k c + 3 * (2^(k - 1) - 2^(k - 1 - firstPos k c))`
    is monotone non-increasing along every pebbling sequence with positive total pebbles. -/
def firstPos (k : Nat) (c : Config) : Nat :=
  let rec go : Nat → Nat
    | 0 => k - 1
    | rem + 1 =>
      let i := k - 1 - rem
      if 1 ≤ c i then i else go rem
  go k

/-- The infinite 2-stack unstackable witness `w^(k) = (1, 0, ..., 0, 2, 2^k - 7)` of size `2^k - 4` on `P_k` (`k ≥ 4`). -/
def wkCfg (k : Nat) : Config :=
  fun i => if i = 0 then 1 else if i = k - 2 then 2 else if i = k - 1 then 2 ^ k - 7 else 0

end UnconditionalPebbling


