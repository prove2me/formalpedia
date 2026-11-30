-- Prove2me | Definitions.hex_d5.hex_c9.Def_MetricSelfDualCompletion_Completion_Host_FieldCodes
-- name    : MetricSelfDualCompletion_Completion_Host_FieldCodes
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:37:32.856135+00:00
-- url     : https://prove2.me/theorems/d5c97564-b38b-594f-a3f6-1247e2fe9c04
-- title:
--   Linear codes over a finite field: dual, distance, bit flattening
-- statement:
--   Basic vocabulary for linear codes over an arbitrary finite field $K$, used to state field-level versions of the binary statements in this mission.
--
--   1. **Dual code.** For a $K$-linear code $C\subseteq K^{\iota}$, its dual is
--   $$C^{\perp}=\{\,y\in K^{\iota} : c\cdot y=\textstyle\sum_{i} c_i y_i=0\ \text{for all } c\in C\,\},$$
--   taken with respect to the standard (Euclidean) dot product.
--   2. **Minimum distance.** $C$ has minimum distance at least $d\in\mathbb R$ if every nonzero codeword $x\in C$ has Hamming weight $|\{i : x_i\neq 0\}|\ge d$.
--   3. **Bit-level flattening.** Given an $\mathbb F_2$-linear identification $e:K\to\mathbb F_2^{r}$ and a $k\times n$ matrix $B$ over $K$, the flattened matrix is the $k\times nr$ binary matrix obtained by replacing every entry $B_{a,j}$ by the $r$ bits $e(B_{a,j})$; column $(j,s)$ (ordered lexicographically) is bit $s$ of entry $j$.
--
--   These notions let one state that an explicit family of $K$-linear codes (output bit by bit) has good distance together with its dual. Binary codes are recovered from such a family by taking binary images with respect to a basis of $K$ over $\mathbb F_2$ and its trace-dual basis.
--
--   **Formalization Note** `codeDualK`, `HasMinDistK` and `flatK` live in namespace `MetricSelfDualCompletion.Completion.Host`; the flattening uses `finProdFinEquiv : Fin n × Fin r ≃ Fin (n*r)`.
-- source:
--   Metric Self-Dual Completion mission (host family layer); standard coding-theory definitions, cf. MacWilliams–Sloane, The Theory of Error-Correcting Codes, Ch. 1 §8 (dual code) and Ch. 10 §5 (binary images / trace-dual bases)

import Mathlib
import Definitions.hex_d3.hex_b8.Def_MetricSelfDualCompletion_Completion_Encoding

namespace MetricSelfDualCompletion.Completion.Host

/-- The dual `C^⊥ = {y : ∀ c ∈ C, c ⬝ᵥ y = 0}` of a linear code `C ⊆ K^ι` over a field `K`,
with respect to the standard dot product. -/
def codeDualK {K : Type*} [Field K] {ι : Type*} [Fintype ι] (C : Submodule K (ι → K)) :
    Submodule K (ι → K) where
  carrier := {y | ∀ c ∈ C, c ⬝ᵥ y = 0}
  add_mem' := by
    intro x y hx hy c hc
    rw [dotProduct_add, hx c hc, hy c hc, add_zero]
  zero_mem' := by
    intro c _
    exact dotProduct_zero c
  smul_mem' := by
    intro a x hx c hc
    rw [dotProduct_smul, hx c hc, smul_zero]

/-- Every nonzero codeword of the `K`-linear code `C` has Hamming weight at least `d`. -/
def HasMinDistK {K : Type*} [Field K] [DecidableEq K] {ι : Type*} [Fintype ι]
    (C : Submodule K (ι → K)) (d : ℝ) : Prop :=
  ∀ x ∈ C, x ≠ 0 → d ≤ (hammingNorm x : ℝ)

/-- Bit-level flattening of a `k × n` matrix over `K`: each entry is replaced by its `r`
coordinates under the `F₂`-linear identification `e : K ≃ F₂^r`, giving a `k × (n·r)` binary
matrix whose column `(j, s)` (ordered by `finProdFinEquiv`) is coordinate `s` of entry `j`. -/
def flatK {K : Type*} [Field K] [Module (ZMod 2) K] {r k n : ℕ}
    (e : K ≃ₗ[ZMod 2] (Fin r → ZMod 2)) (B : Fin k → Fin n → K) : Fin k → Fin (n * r) → ZMod 2 :=
  fun a idx => e (B a (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2

end MetricSelfDualCompletion.Completion.Host


