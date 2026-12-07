-- Prove2me | Definitions.hex_50.hex_26.Def_QCircuitGrowth_Discrete
-- name    : QCircuitGrowth_Discrete
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:17.547252+00:00
-- url     : https://prove2.me/theorems/502646ec-f8cd-567a-b381-e4f05e0d2e76
-- title:
--   Discrete gate sets: word length $C(g)$ and the walk $g_k=h_1\cdots h_k$
-- statement:
--   For a set $S$ of gates in a group (here $SU(2^n)$ with its subspace topology and Borel $\sigma$-algebra), the **complexity** of $g$ with respect to $S$ is its word length
--
--   $$C(g)=\min\{\ell : g=s_1s_2\cdots s_\ell,\ s_i\in S\}\in\mathbb N\cup\{\infty\},$$
--
--   with $C(\mathbb 1)=0$ (empty product). For a sequence $h_1,h_2,\dots$ of gates the walk is $g_k=h_1h_2\cdots h_k$, and $h_{a+1}\cdots h_{a+k}$ is the segment of $k$ steps after the first $a$.
--
--   These are the objects of Section IV.
--
--   **Formalization Note** Sequences are indexed from $0$ in Lean: `h 0` is the paper's $h_1$, `walk h k` $=h_1\cdots h_k$ and `walkSegment h a k` $=h_{a+1}\cdots h_{a+k}$.
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Section IV p. 2

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates

/-!
# Discrete gate sets: word length and the random product `g_k`

Zhi Li, *Short Proofs of Linear Growth of Quantum Circuit Complexity*, arXiv:2205.05668v1,
Section IV (p. 2).

`SU(2^n)` as a group (`SUgrp n`, subspace topology of the matrix space, Borel σ-algebra). For a gate
set `S`, the complexity of `g` is its word length: the least number of elements of `S` whose
product is `g` (`0` for the identity, `⊤` if `g` is not such a product). Along a sequence
`h₁, h₂, …` the walk is `g_k = h₁ h₂ ⋯ h_k` (`g_0 = 𝟙`).
-/

namespace QCircuitGrowth

/-- `SU(2^n)` as a group. -/
abbrev SUgrp (n : ℕ) := ↥(Matrix.specialUnitaryGroup (Qubits n) ℂ)

/-- Borel σ-algebra on `SU(2^n)` (subspace topology of the matrix space). -/
noncomputable instance SUgrp.measurableSpace (n : ℕ) : MeasurableSpace (SUgrp n) := borel _

instance SUgrp.borelSpace (n : ℕ) : BorelSpace (SUgrp n) := ⟨rfl⟩

/-- Word length of `g` with respect to `S`: the least length of a list of elements of `S` whose
product is `g` (`⊤` if there is none). -/
noncomputable def wordLength {G : Type*} [Monoid G] (S : Set G) (g : G) : ℕ∞ :=
  ⨅ (l : List G) (_ : (∀ s ∈ l, s ∈ S) ∧ l.prod = g), (l.length : ℕ∞)

/-- The product `h_a h_{a+1} ⋯ h_{a+k-1}` of `k` consecutive steps starting at index `a`
(steps are indexed from `0`: `h 0` is the paper's `h₁`). -/
def walkSegment {G : Type*} [Monoid G] (h : ℕ → G) (a k : ℕ) : G :=
  (List.ofFn fun i : Fin k => h (a + i)).prod

/-- The walk `g_k = h₁ h₂ ⋯ h_k` (paper indexing), i.e. `h 0 ⋯ h (k-1)`. -/
def walk {G : Type*} [Monoid G] (h : ℕ → G) (k : ℕ) : G := walkSegment h 0 k

end QCircuitGrowth


