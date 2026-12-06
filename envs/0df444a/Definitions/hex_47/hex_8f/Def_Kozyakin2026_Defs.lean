-- Prove2me | Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
-- name    : Kozyakin2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T01:43:27.90888+00:00
-- url     : https://prove2.me/theorems/478f78f2-9201-54fc-b3bc-953a71060c3b
-- title:
--   Alternating matrix products $A_nB_n\cdots A_mB_m$ and the boundedness conditions (1), (2), (4), (8), (9)
-- statement:
--   For $N\times M$ matrices $A_i$ and $M\times N$ matrices $B_i$ (real or complex), the alternating product of $j$ pairs starting at index $m$; condition (1) (every $\{A_n\}\in\mathcal A^{\mathbb N}$ admits $\{B_n\}\in\mathcal B^{\mathbb N}$ with bounded products $A_nB_n\cdots A_1B_1$), the uniform principle (2), the prefix version (4), the tail conditions (8) and (9); the sets $\mathcal A^{\mathbb N}(C)$ and $\mathcal A_*^{\mathbb N}(C)$ inside the sequence space. The norm is an arbitrary function on $N\times N$ matrices.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), Section 1 (conditions (1), (2)), Section 2 (prefix sequences, (4), the set $\mathcal A^{\mathbb N}(C)$), Section 3 ((8), (9), the set $\mathcal A_*^{\mathbb N}(C)$)

import Mathlib

/-!
# Kozyakin (2026): boundedness of matrix products with alternating factors

Definitions for V. Kozyakin, "The problem of boundedness of matrix products with alternating
factors from two sets of matrices revisited", arXiv:2611.40825v1 (2026).

Matrices have entries in `𝕜` (`ℝ` or `ℂ`, via `RCLike`). `𝒜` is a set of `N × M` matrices and
`ℬ` a set of `M × N` matrices, so every product `A_n B_n ⋯ A_m B_m` is an `N × N` matrix.
Sequences are indexed from `0`: the paper's `A_1, A_2, …` are `A 0, A 1, …`.

The paper never fixes the norm. Every condition below takes the "norm" as an arbitrary function
`nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ`; any matrix norm is a special case.
-/

namespace Kozyakin2026

variable {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}

/-- `segProd A B m j = A (m+j-1) * B (m+j-1) * ⋯ * A m * B m`, the product of the `j` alternating
pairs starting at index `m` (and `1` when `j = 0`). In the paper's 1-based notation,
`A_n B_n ⋯ A_m B_m` is `segProd A B (m-1) (n-m+1)`. -/
def segProd (A : ℕ → Matrix (Fin N) (Fin M) 𝕜) (B : ℕ → Matrix (Fin M) (Fin N) 𝕜) (m : ℕ) :
    ℕ → Matrix (Fin N) (Fin N) 𝕜
  | 0 => 1
  | j + 1 => A (m + j) * B (m + j) * segProd A B m j

/-- Condition (1): for every sequence `{A_n} ∈ 𝒜^ℕ` there is `{B_n} ∈ ℬ^ℕ` with
`sup_n ‖A_n B_n ⋯ A_1 B_1‖ < ∞`. -/
def Cond1 (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ) : Prop :=
  ∀ A : ℕ → Matrix (Fin N) (Fin M) 𝕜, (∀ i, A i ∈ 𝒜) →
    ∃ B : ℕ → Matrix (Fin M) (Fin N) 𝕜, (∀ i, B i ∈ ℬ) ∧
      ∃ C : ℝ, ∀ n, nrm (segProd A B 0 (n + 1)) ≤ C

/-- Statement (2), the uniform boundedness principle: there is `C < ∞` such that for every
`{A_n} ∈ 𝒜^ℕ` some `{B_n} ∈ ℬ^ℕ` gives `‖A_n B_n ⋯ A_1 B_1‖ ≤ C` for all `n`. -/
def Cond2 (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ) : Prop :=
  ∃ C : ℝ, ∀ A : ℕ → Matrix (Fin N) (Fin M) 𝕜, (∀ i, A i ∈ 𝒜) →
    ∃ B : ℕ → Matrix (Fin M) (Fin N) 𝕜, (∀ i, B i ∈ ℬ) ∧
      ∀ n, nrm (segProd A B 0 (n + 1)) ≤ C

/-- Statement (4) for the prefix `X = (X_1, …, X_k)` (here `X : Fin k → _`): there is `C < ∞`
such that for every `X`-prefix sequence `{A_n}` (that is, `A_i = X_i` for `i ≤ k`) some
`{B_n} ∈ ℬ^ℕ` gives `‖A_n B_n ⋯ A_1 B_1‖ ≤ C` for all `n`. -/
def Cond4 (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ) {k : ℕ} (X : Fin k → Matrix (Fin N) (Fin M) 𝕜) : Prop :=
  ∃ C : ℝ, ∀ A : ℕ → Matrix (Fin N) (Fin M) 𝕜, (∀ i, A i ∈ 𝒜) → (∀ i : Fin k, A i = X i) →
    ∃ B : ℕ → Matrix (Fin M) (Fin N) 𝕜, (∀ i, B i ∈ ℬ) ∧
      ∀ n, nrm (segProd A B 0 (n + 1)) ≤ C

/-- Statement (8): for every `{A_n} ∈ 𝒜^ℕ` there is `{B_n} ∈ ℬ^ℕ` with
`sup_{n ≥ m ≥ 1} ‖A_n B_n ⋯ A_m B_m‖ < ∞` (all tail products bounded). -/
def Cond8 (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ) : Prop :=
  ∀ A : ℕ → Matrix (Fin N) (Fin M) 𝕜, (∀ i, A i ∈ 𝒜) →
    ∃ B : ℕ → Matrix (Fin M) (Fin N) 𝕜, (∀ i, B i ∈ ℬ) ∧
      ∃ C : ℝ, ∀ m j, nrm (segProd A B m (j + 1)) ≤ C

/-- Statement (9), read with `𝒜^ℕ` in place of the undefined `𝒜^ℕ_X` (as the paper's proof
concludes): there is `C < ∞` such that for every `{A_n} ∈ 𝒜^ℕ` some `{B_n} ∈ ℬ^ℕ` gives
`‖A_n B_n ⋯ A_m B_m‖ ≤ C` for all `n ≥ m ≥ 1`. -/
def Cond9 (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ) : Prop :=
  ∃ C : ℝ, ∀ A : ℕ → Matrix (Fin N) (Fin M) 𝕜, (∀ i, A i ∈ 𝒜) →
    ∃ B : ℕ → Matrix (Fin M) (Fin N) 𝕜, (∀ i, B i ∈ ℬ) ∧
      ∀ m j, nrm (segProd A B m (j + 1)) ≤ C

/-- The set `𝒜^ℕ(C)` of Lemma 1, inside the sequence space `ℕ → 𝒜`: sequences `{A_i}` for which
some `{B_i} ∈ ℬ^ℕ` gives `‖A_i B_i ⋯ A_1 B_1‖ ≤ C` for all `i`. -/
def setAN (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (C : ℝ) : Set (ℕ → 𝒜) :=
  {a | ∃ b : ℕ → ℬ, ∀ n, nrm (segProd (fun i => (a i : Matrix (Fin N) (Fin M) 𝕜))
    (fun i => (b i : Matrix (Fin M) (Fin N) 𝕜)) 0 (n + 1)) ≤ C}

/-- The set `𝒜*^ℕ(C)` of Lemma 2: sequences `{A_i}` for which some `{B_i} ∈ ℬ^ℕ` gives
`‖A_n B_n ⋯ A_m B_m‖ ≤ C` for all `n ≥ m ≥ 1`. -/
def setANstar (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (C : ℝ) : Set (ℕ → 𝒜) :=
  {a | ∃ b : ℕ → ℬ, ∀ m j, nrm (segProd (fun i => (a i : Matrix (Fin N) (Fin M) 𝕜))
    (fun i => (b i : Matrix (Fin M) (Fin N) 𝕜)) m (j + 1)) ≤ C}

end Kozyakin2026


