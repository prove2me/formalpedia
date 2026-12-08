-- Prove2me | Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
-- name    : BipartiteQS_SchurWeyl_TensorActions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:59:52.368226+00:00
-- url     : https://prove2.me/theorems/6378c691-60fe-5732-a19c-40a30b495881
-- title:
--   The actions (1.4)–(1.5) of $S_k$ and $U(d)$ on $(\mathbb C^d)^{\otimes k}$, their group-algebra extension, weight vectors, lexicographic order and holomorphic representations of $GL(d)$
-- statement:
--   Write $(\mathbb C^d)^{\otimes k}$ in the product basis $|e_{i_1}\rangle\otimes\cdots\otimes|e_{i_k}\rangle$, indexed by words $i=(i_1,\dots,i_k)\in\{0,\dots,d-1\}^k$.
--
--   - **Permutations** (1.4), p. 7: $V(\pi)\,|e_{i_1}\rangle\otimes\cdots\otimes|e_{i_k}\rangle=|e_{i_{\pi^{-1}(1)}}\rangle\otimes\cdots\otimes|e_{i_{\pi^{-1}(k)}}\rangle$, as a matrix on words. Its extension to the group algebra is $V(a)=\sum_\pi a(\pi)V(\pi)$.
--   - **Tensor powers** (1.5): $(A^{\otimes k})_{ij}=\prod_mA_{i_mj_m}$, and $|v\rangle^{\otimes k}$ with entries $\prod_m v_{i_m}$. The sets $\{U^{\otimes k}\}$ for $U\in SU(d)$, $U\in U(d)$, $A\in GL(d)$, and $\{V(\pi)\}$.
--   - **Weight vectors** (§1.3.2, p. 19): $x$ has weight $f\in\mathbb Z^d$ if $U^{\otimes k}x=u_1^{f_1}\cdots u_d^{f_d}x$ for every diagonal unitary $U=\mathrm{Diag}(u_1,\dots,u_d)$.
--   - **Lexicographic order** on $\mathbb Z^r$: $f<g$ iff the first nonzero difference $g_i-f_i$ is positive (pp. 12, 19).
--   - **Holomorphic representations of $GL(d)$**: a homomorphism $GL(d)\to M_n(\mathbb C)$ whose matrix entries are the restriction of a complex-differentiable map on the open set of invertible matrices. These are the representations obtained by complexifying representations of $U(d)$ (§1.3.2–1.3.3). Restriction to $U(d)\subset GL(d)$.
--
--   **Formalization Note** Letters and positions are $0$-based.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, §1.1.3, pp. 7–8, (1.4)–(1.6); §1.3.2–1.3.3, pp. 19–20

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra

set_option autoImplicit false

/-!
# The actions of `S_k` and `U(d)` on `(ℂ^d)^{⊗k}`, weights, holomorphic representations of `GL(d)`

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, §1.1.3 (p. 7, (1.4)–(1.5); p. 8, (1.6)), §1.3.2 (pp. 19–20, weights)
and §1.3.3 (p. 20, `GL(d)` as the complexification of `U(d)`).

Conventions.
* `(ℂ^d)^{⊗k}` is written in the product basis `|e_{i₁}⟩ ⊗ ⋯ ⊗ |e_{i_k}⟩`, indexed by words
  `i : Fin k → Fin d` (`Word d k`); an operator on it is a matrix indexed by words, a vector is a
  function `Word d k → ℂ`. Positions and letters are `0`-based (the thesis's `1, …, k` and
  `1, …, d`).
* `permOp π` is the operator (1.4): `|e_{i₁}⟩ ⊗ ⋯ ⊗ |e_{i_k}⟩ ↦ |e_{i_{π⁻¹(1)}}⟩ ⊗ ⋯ ⊗
  |e_{i_{π⁻¹(k)}}⟩`, i.e. the basis vector of the word `i` goes to that of `i ∘ π⁻¹`; it is a
  representation: `permOp (π σ) = permOp π * permOp σ`.
* `tensorPow k A = A^{⊗k}`, the action (1.5) of `U ∈ U(d)` (and of any matrix).
* `permAlg a = V(a) = ∑_π a(π) V(π)`, the extension (19) of the representation (1.4) to the group
  algebra `A(S_k)`.
-/

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- Words `i = (i₁, …, i_k)` with letters in `{0, …, d-1}`: the labels of the product basis of
`(ℂ^d)^{⊗k}`. -/
abbrev Word (d k : ℕ) := Fin k → Fin d

/-- The natural representation (1.4) of `π ∈ S_k` on `(ℂ^d)^{⊗k}` as a matrix:
`V(π) |e_i⟩ = |e_{i ∘ π⁻¹}⟩`, so the `(i, j)` entry is `1` iff `i = j ∘ π⁻¹`. -/
def permOp (d k : ℕ) (π : Equiv.Perm (Fin k)) : Matrix (Word d k) (Word d k) ℂ :=
  fun i j => if i = j ∘ π.symm then 1 else 0

/-- The extension `V(a) = ∑_π a(π) V(π)` of (1.4) to the group algebra `A(S_k)` ((19), p. xxiii). -/
noncomputable def permAlg (d k : ℕ) (a : MonoidAlgebra ℂ (Equiv.Perm (Fin k))) :
    Matrix (Word d k) (Word d k) ℂ :=
  ∑ π : Equiv.Perm (Fin k), a.coeff π • permOp d k π

/-- The tensor power `A^{⊗k}` (1.5): `(A^{⊗k})_{i j} = ∏_m A_{i_m j_m}`. -/
def tensorPow (k : ℕ) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Word d k) (Word d k) ℂ :=
  fun i j => ∏ m : Fin k, A (i m) (j m)

/-- The vector `|v⟩^{⊗k}`: `(|v⟩^{⊗k})_i = ∏_m v_{i_m}`. -/
def tensorPowVec (k : ℕ) {d : ℕ} (v : Fin d → ℂ) : Word d k → ℂ :=
  fun i => ∏ m : Fin k, v (i m)

/-- The basis vector `|e_{i₁}⟩ ⊗ ⋯ ⊗ |e_{i_k}⟩` of the word `w`. -/
def basisVec {d k : ℕ} (w : Word d k) : Word d k → ℂ := Pi.single w 1

/-- The tensor representation of `SU(d)` on `(ℂ^d)^{⊗k}`: the set `{U^{⊗k} | U ∈ SU(d)}`. -/
def tensorSetSU (d k : ℕ) : Set (Matrix (Word d k) (Word d k) ℂ) :=
  {X | ∃ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, X = tensorPow k U}

/-- The tensor representation of `U(d)` on `(ℂ^d)^{⊗k}`: the set `{U^{⊗k} | U ∈ U(d)}`. -/
def tensorSetU (d k : ℕ) : Set (Matrix (Word d k) (Word d k) ℂ) :=
  {X | ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, X = tensorPow k U}

/-- The tensor representation of `GL(d)` on `(ℂ^d)^{⊗k}`: the set `{A^{⊗k} | A ∈ GL(d)}`. -/
def tensorSetGL (d k : ℕ) : Set (Matrix (Word d k) (Word d k) ℂ) :=
  {X | ∃ A : Matrix (Fin d) (Fin d) ℂ, IsUnit A ∧ X = tensorPow k A}

/-- The set `{V(π) | π ∈ S_k}` of permutation operators (1.4). -/
def permSet (d k : ℕ) : Set (Matrix (Word d k) (Word d k) ℂ) :=
  Set.range (permOp d k)

/-- `x` is a **weight vector** of weight `f ∈ ℤ^d` (§1.3.2, p. 19) for the torus of diagonal
unitaries: `U^{⊗k} x = u^f x = u₁^{f₁} ⋯ u_d^{f_d} x` for every `U = Diag(u₁, …, u_d)` with
`|u_i| = 1`. -/
def IsWeightVector {d k : ℕ} (x : Word d k → ℂ) (f : Fin d → ℤ) : Prop :=
  ∀ u : Fin d → ℂ, (∀ i, ‖u i‖ = 1) →
    (tensorPow k (Matrix.diagonal u)) *ᵥ x = (∏ i, u i ^ f i) • x

/-- Lexicographic order on weights and frames (pp. 12, 19): `f < g` iff the first nonzero
difference `g_i − f_i` is positive. -/
def LexLT {r : ℕ} (f g : Fin r → ℤ) : Prop :=
  ∃ i : Fin r, (∀ j : Fin r, j < i → f j = g j) ∧ f i < g i

/-- A finite-dimensional representation `ρ` of `GL(d)` on `ℂⁿ` (as a homomorphism into
`n × n` matrices) is **holomorphic** if its matrix entries are holomorphic functions of the
entries of `g`: they are the restriction of a complex-differentiable map on the open set of
invertible matrices. These are the representations of `GL(d)` that correspond to
representations of `U(d)` by complexification (§1.3.2, p. 19; §1.3.3, p. 20). -/
def IsHolomorphicRep {d n : ℕ}
    (ρ : Matrix.GeneralLinearGroup (Fin d) ℂ →* Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ F : (Fin d → Fin d → ℂ) → (Fin n → Fin n → ℂ),
    DifferentiableOn ℂ F {M | (Matrix.of M).det ≠ 0} ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin d) ℂ,
        F (fun i j => (g : Matrix (Fin d) (Fin d) ℂ) i j) = fun i j => ρ g i j

/-- The restriction of a representation of `GL(d)` to `U(d) ⊂ GL(d)`. -/
noncomputable def restrictU {d n : ℕ}
    (ρ : Matrix.GeneralLinearGroup (Fin d) ℂ →* Matrix (Fin n) (Fin n) ℂ) :
    Matrix.unitaryGroup (Fin d) ℂ →* Matrix (Fin n) (Fin n) ℂ :=
  ρ.comp Unitary.toUnits

end BipartiteQS.SchurWeyl


