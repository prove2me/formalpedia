-- Prove2me | Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
-- name    : RealQT_Ibar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:21.780952+00:00
-- url     : https://prove2.me/theorems/fba34391-eb18-5a31-9672-9659b5bcd46b
-- title:
--   The $n$-fold real representation $(\bar I^{(n)},\bar J^{(n)})$ of the complex units
-- statement:
--   Let $I=\begin{pmatrix}1&0\\0&1\end{pmatrix}$ and $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, so that $J^2=-I$: the pair $(I,J)$ is the two-dimensional real representation of the complex units $(1,i)$ (Definition B.1). The **$n$-fold representation** is the pair of $2^n\times 2^n$ real matrices defined by the recursion of Definition B.2:
--
--   $$
--   \bar I^{(1)}=I,\quad \bar J^{(1)}=J,\qquad
--   \bar I^{(n)}=\tfrac12\big(\bar I^{(n-1)}\otimes_K I-\bar J^{(n-1)}\otimes_K J\big),\quad
--   \bar J^{(n)}=\tfrac12\big(\bar J^{(n-1)}\otimes_K I+\bar I^{(n-1)}\otimes_K J\big).
--   $$
--
--   For $n\ge2$, $\bar I^{(n)}$ is a rank-2 projector, not the identity. These matrices replace $1$ and $i$ when an $n$-partite complex matrix is mapped to a real one (Definition A.5).
--
--   The same pair with its $k$ tensor factors labelled by a finite ordered set $F$ ($k=|F|$, factors enumerated in increasing order) is also provided, together with the identification $(\mathbb R^2)^{\otimes j}\otimes(\mathbb R^2)^{\otimes k}\cong(\mathbb R^2)^{\otimes(j+k)}$ (first $j$ factors, then $k$).
--
--   **Formalization Note** $(\mathbb R^2)^{\otimes n}$ is indexed by $\{0,1\}^n$ (`Fin n → Fin 2`), one coordinate per tensor factor; Kronecker products are written entrywise, the last coordinate indexing the newly added factor. The source defines the pair only for $n\ge1$; Lean assigns the placeholder values $(1,0)$ at $n=0$, and every statement of the mission assumes $n\ge1$.
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, S.I. B, Definition B.1 (eq. (63)) and Definition B.2 (eq. (64)), p. 43 (PDF p. 43)

import Mathlib

open scoped Kronecker

namespace RealQT

/-!
# The n-fold two-dimensional real representation of the complex units (Definitions B.1, B.2)

T. Hoffreumon and M. P. Woods, *Quantum theory based on real numbers cannot be experimentally
falsified*, arXiv:2603.19208v1, Supplementary Information B, Definition B.1 (eq. (63)) and
Definition B.2 (eq. (64)), p. 43.

`I = 1₂` and `J = [[0, -1], [1, 0]]` form the two-dimensional real representation of `(1, i)`.
The n-fold pair `(Ī⁽ⁿ⁾, J̄⁽ⁿ⁾)` of `2ⁿ × 2ⁿ` real matrices is defined by the recursion
`Ī⁽¹⁾ = I`, `J̄⁽¹⁾ = J`,
`Ī⁽ⁿ⁾ = ½(Ī⁽ⁿ⁻¹⁾ ⊗ I − J̄⁽ⁿ⁻¹⁾ ⊗ J)`, `J̄⁽ⁿ⁾ = ½(J̄⁽ⁿ⁻¹⁾ ⊗ I + Ī⁽ⁿ⁻¹⁾ ⊗ J)`.

**Formalization Note.**
* `ℝ^{2ⁿ}` is indexed by `Fin n → Fin 2`: one `Fin 2` coordinate per tensor factor ("fold").
  The Kronecker product `X ⊗ Y` of an `(n-1)`-fold matrix with a 2×2 matrix is written entrywise:
  the first `n-1` coordinates (`Fin.init`) index `X`, the last one (`Fin.last`) indexes `Y`.
* The source heading says `n ∈ ℕ₀` but the recursion starts at `n = 1`; `Ī⁽⁰⁾, J̄⁽⁰⁾` are not
  defined in the source. Lean gives them the placeholder values `1` and `0` (1×1 matrices); every
  statement of the mission that uses `Ibar n` or `Jbar n` assumes `1 ≤ n`.
* `phaseAppend j k` is the explicit identification `(ℝ²)^{⊗j} ⊗ (ℝ²)^{⊗k} ≅ (ℝ²)^{⊗(j+k)}`
  (first `j` folds, then `k` folds), used for Kronecker products of a `j`-fold and a `k`-fold
  matrix.
* `IbarOn F`, `JbarOn F` transport `Ī⁽ᵏ⁾, J̄⁽ᵏ⁾` (`k = |F|`) to folds labelled by a finite linearly
  ordered set `F` (e.g. a block of parties), enumerating `F` in increasing order. For `F = Fin n`
  this is `Ī⁽ⁿ⁾, J̄⁽ⁿ⁾` itself.
-/

/-- The 2×2 identity `I` (eq. (63a)). -/
def I2 : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- The 2×2 matrix `J = [[0, -1], [1, 0]]` (eq. (63b)), `J² = -1`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The pair `(Ī⁽ⁿ⁾, J̄⁽ⁿ⁾)` by the recursion (64) of Definition B.2 (placeholder `(1, 0)` at the
undefined value `n = 0`). -/
noncomputable def IJbar : (n : ℕ) →
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ × Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ
  | 0 => (1, 0)
  | 1 => (Matrix.of fun x y => I2 (x 0) (y 0), Matrix.of fun x y => J2 (x 0) (y 0))
  | (n + 2) =>
      (Matrix.of fun x y => (1 / 2 : ℝ) *
          ((IJbar (n + 1)).1 (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) -
           (IJbar (n + 1)).2 (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))),
       Matrix.of fun x y => (1 / 2 : ℝ) *
          ((IJbar (n + 1)).2 (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) +
           (IJbar (n + 1)).1 (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))))

/-- `Ī⁽ⁿ⁾` (Definition B.2, eq. (64a)). -/
noncomputable def Ibar (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ := (IJbar n).1

/-- `J̄⁽ⁿ⁾` (Definition B.2, eq. (64b)). -/
noncomputable def Jbar (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ := (IJbar n).2

/-- The identification `(ℝ²)^{⊗j} ⊗ (ℝ²)^{⊗k} ≅ (ℝ²)^{⊗(j+k)}`: the first `j` folds, then the
last `k` folds. -/
def phaseAppend (j k : ℕ) : (Fin j → Fin 2) × (Fin k → Fin 2) ≃ (Fin (j + k) → Fin 2) :=
  (Equiv.sumArrowEquivProdArrow (Fin j) (Fin k) (Fin 2)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Fin 2)))

/-- The increasing enumeration `Fin |F| ≃ F` of a finite linearly ordered set of folds. -/
noncomputable def orderEnum (F : Type*) [Fintype F] [LinearOrder F] : Fin (Fintype.card F) ≃ F :=
  (monoEquivOfFin F rfl).toEquiv

/-- `Ī⁽ᵏ⁾` with its `k = |F|` folds labelled by `F` in increasing order. -/
noncomputable def IbarOn (F : Type*) [Fintype F] [LinearOrder F] :
    Matrix (F → Fin 2) (F → Fin 2) ℝ :=
  Matrix.reindex (Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2)))
    (Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))) (Ibar (Fintype.card F))

/-- `J̄⁽ᵏ⁾` with its `k = |F|` folds labelled by `F` in increasing order. -/
noncomputable def JbarOn (F : Type*) [Fintype F] [LinearOrder F] :
    Matrix (F → Fin 2) (F → Fin 2) ℝ :=
  Matrix.reindex (Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2)))
    (Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))) (Jbar (Fintype.card F))

end RealQT


