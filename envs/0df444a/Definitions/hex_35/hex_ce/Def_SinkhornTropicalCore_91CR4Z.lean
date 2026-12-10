-- Prove2me | Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z
-- name    : SinkhornTropicalCore_91CR4Z
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T19:04:13.526453+00:00
-- url     : https://prove2.me/theorems/35ce3750-176e-584c-83ca-a585f09167df
-- title:
--   Core Lean 4 Definitions for Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for E
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport** (`ARR-2026-15YWB6H0GB91CR4Z`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SinkhornTropicalCore.lean` ([AIRR.SCIENCE record `ARR-2026-15YWB6H0GB91CR4Z`](https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean (definitions)

/-
  SinkhornTropicalCore.lean
  Standalone Lean 4.36.0 formalization (zero Mathlib, zero sorry, zero grind,
  zero custom axioms, -DwarningAsError=true) of the exact algebraic and
  combinatorial core for:
    "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection,
     and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport"
-/

namespace SinkhornTropicalCore

/-! ## Section 1: Arbitrary-n Uniqueness of Cut-Balanced Tropical Potentials (Theorem 3.1) -/

/-- Reduced cost `Cbar(C, f, i, j) = C i j - f i + f j`. -/
def reducedCost {n : Nat} (C : Fin n → Fin n → Int) (f : Fin n → Int)
    (i j : Fin n) : Int :=
  C i j - f i + f j

/-- A potential `f : Fin n → Int` is cut-balanced for cost matrix `C` if for every
    nontrivial cut `S : Fin n → Bool`, there exist boundary witnesses attaining
    an exact common minimum `Φ` in both directions `S → Sᶜ` and `Sᶜ → S`. -/
def IsCutBalanced {n : Nat} (C : Fin n → Fin n → Int) (f : Fin n → Int) : Prop :=
  ∀ (S : Fin n → Bool),
    (∃ i, S i = true) → (∃ j, S j = false) →
    ∃ Φ : Int,
      (∀ i j, S i = true → S j = false → Φ ≤ reducedCost C f i j) ∧
      (∃ i j, S i = true ∧ S j = false ∧ reducedCost C f i j = Φ) ∧
      (∀ i j, S i = false → S j = true → Φ ≤ reducedCost C f i j) ∧
      (∃ i j, S i = false ∧ S j = true ∧ reducedCost C f i j = Φ)

/-- Theorem 2 (Exact Cycle-Sum Potential Invariance):
    Along any directed walk `v₀ → v₁ → … → v_L`, the sum of reduced costs telescopes
    by `f v_L - f v_0`; in particular, for every closed directed cycle (`v_L = v_0`),
    the cycle weight is identically invariant under arbitrary potential shifts `f`. -/
def walkCost {n : Nat} (C : Fin n → Fin n → Int) : List (Fin n) → Int
  | [] => 0
  | [_] => 0
  | u :: v :: rest => C u v + walkCost C (v :: rest)

/-! ## Section 2: Bipartite Dirichlet Form & Exact 2×2 / L-Cycle Identities (Theorems 2.1 & 5.1) -/

/-! ## Section 3: 1D Quadratic Birkhoff Separation & Monge Spanning-Tree Acceleration (Theorem 5.1) -/

/-- Theorem 9 (Exact Quadratic Monge Submodularity & Cross-Ratio):
    For `C(i, j) = (i - j)²`, any `i < i'` and `j < j'` obey the exact cross-ratio identity
    `C(i, j') + C(i', j) - C(i, j) - C(i', j') = 2 (i' - i) (j' - j) > 0`. -/
def quadCost (i j : Int) : Int := (i - j) * (i - j)

end SinkhornTropicalCore


