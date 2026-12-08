-- Prove2me | Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace
-- name    : RennerSymIndep_SymSubspace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:44:58.9738+00:00
-- url     : https://prove2.me/theorems/6dee86dc-c751-5c97-8fc7-575b5b967395
-- title:
--   Permutation unitaries, the symmetric subspace $\mathrm{Sym}^n(\mathcal H)$, its projector, density operators on it and partial traces
-- statement:
--   Let $\mathcal H=\mathbb C^I$ ($I$ finite, $d=|I|$) and $\mathcal H^{\otimes n}=\mathbb C^{I^n}$: a vector is a function of the labels $x=(x_1,\dots,x_n)$, and $\varphi_1\otimes\cdots\otimes\varphi_n$ has coordinates $x\mapsto\prod_i\varphi_i(x_i)$.
--
--   - For $\pi\in S_n$, the unitary $\pi$ maps $\varphi_1\otimes\cdots\otimes\varphi_n$ to $\varphi_{\pi^{-1}(1)}\otimes\cdots\otimes\varphi_{\pi^{-1}(n)}$; in coordinates $(\pi\Psi)(x)=\Psi(x\circ\pi)$, i.e. the matrix $\pi_{x,y}=[y=x\circ\pi]$ (p. 5).
--   - $\mathrm{Sym}^n(\mathcal H)=\{\Psi\in\mathcal H^{\otimes n}:\pi\Psi=\Psi\ \forall\pi\in S_n\}$ (p. 5), and $P_{\mathrm{Sym}^n(\mathcal H)}$ is the orthogonal projector onto it.
--   - The range (support) of an operator $X$ on $\mathcal H^{\otimes n}$ is $\{X\Psi\}$; a **density operator on $\mathrm{Sym}^n(\mathcal H)$** is a density operator whose range lies in $\mathrm{Sym}^n(\mathcal H)$ (stronger than $\pi\rho\pi^\dagger=\rho$, footnote 14, p. 6).
--   - $\operatorname{tr}_k$, the partial trace over the last $k$ of $n+k$ subsystems: $(\operatorname{tr}_kX)(x,y)=\sum_{z\in I^k}X(xz,yz)$, $xz$ the concatenation (p. 7).
--   - $\operatorname{tr}_{\mathcal K^{\otimes N}}$ on $(\mathcal H\otimes\mathcal K)^{\otimes N}$ with $\mathcal K=\mathbb C^I$: site $i$ carries a pair $(h_i,k_i)\in I\times I$ (first $\mathcal H$, then $\mathcal K$), and $(\operatorname{tr}_{\mathcal K^{\otimes N}}X)(x,y)=\sum_{z\in I^N}X((x_i,z_i)_i,(y_i,z_i)_i)$ (Lemma 2, p. 6).
--
--   **Formalization Note** The coordinate convention $(\pi\Psi)(x)=\Psi(x\circ\pi)$ is the paper's action on product vectors; the other convention ($x\circ\pi^{-1}$) gives the same $\mathrm{Sym}^n$, the same set of operators $\{\pi\}$ and the same existential statements.
-- source:
--   R. Renner, Symmetry implies independence, arXiv:quant-ph/0703069v1, Appendix A, p. 5; footnote 14, p. 6; Appendix B, p. 7

import Mathlib
import Definitions.hex_13.hex_7a.Def_RennerSymIndep_Operators

set_option autoImplicit false

open scoped Matrix ComplexOrder

/-!
# Permutations of tensor factors, the symmetric subspace `Sym^n(H)`, partial traces

Objects of *Symmetry implies independence* (R. Renner, arXiv:quant-ph/0703069v1, Appendix A,
p. 5; partial traces p. 6–7).

The single-site space is `H = ℂ^I` (`I` a finite type, `d = |I|`), and
`H^{⊗n} = EuclideanSpace ℂ (Fin n → I)`: a vector is a function of the `n` single-site basis labels
`x = (x₀, …, x_{n-1})`, and the product vector `φ₁ ⊗ ⋯ ⊗ φₙ` has coordinates `x ↦ ∏ᵢ φᵢ(xᵢ)`.

* `permMatrix π` is the unitary of `π ∈ S_n` mapping `φ₁ ⊗ ⋯ ⊗ φₙ` to
  `φ_{π⁻¹(1)} ⊗ ⋯ ⊗ φ_{π⁻¹(n)}` (p. 5); in coordinates `(πΨ)(x) = Ψ(x ∘ π)`.
* `symSubspace I n = Sym^n(H) = {Ψ ∈ H^{⊗n} : πΨ = Ψ ∀π ∈ S_n}` (p. 5).
* `symProj I n = P_{Sym^n(H)}`, the orthogonal projector onto `Sym^n(H)`.
* `IsDensityOnSym ρ`: a density operator on `Sym^n(H)`: positive semidefinite, trace one and
  range inside `Sym^n(H)` (footnote 14, p. 6: stronger than permutation invariance).
* `ptraceLast n k X = tr_k X`, the partial trace over the last `k` of `n + k` subsystems (p. 7).
* `ptraceK N X = tr_{K^{⊗N}} X` for `X` on `(H ⊗ K)^{⊗N}` with `K = ℂ^I` (Lemma 2, p. 6): a site
  of `(H ⊗ K)^{⊗N}` carries a pair of labels `(h, k) ∈ I × I`, and every `K` factor is traced out.
-/

noncomputable section

namespace RennerSymIndep

/-- The permutation unitary of `π ∈ S_n` on `H^{⊗n}`, `H = ℂ^I`, as a matrix:
`(πΨ)(x) = Ψ(x ∘ π)`, i.e. `φ₁ ⊗ ⋯ ⊗ φₙ ↦ φ_{π⁻¹(1)} ⊗ ⋯ ⊗ φ_{π⁻¹(n)}`. -/
def permMatrix {I : Type*} [DecidableEq I] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → I) (Fin n → I) ℂ :=
  fun x y => if y = x ∘ π then 1 else 0

/-- The permutation unitary of `π` as a linear map on `H^{⊗n} = EuclideanSpace ℂ (Fin n → I)`. -/
def permLin {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ (Fin n → I) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → I) :=
  Matrix.toEuclideanLin (permMatrix π)

/-- The symmetric subspace `Sym^n(H) = {Ψ ∈ H^{⊗n} : πΨ = Ψ for all π ∈ S_n}` of `H^{⊗n}`,
`H = ℂ^I`. -/
def symSubspace (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n → I)) :=
  ⨅ π : Equiv.Perm (Fin n), LinearMap.eqLocus (permLin (I := I) π) LinearMap.id

/-- The orthogonal projector `P_{Sym^n(H)}` onto the symmetric subspace, as a matrix. -/
def symProj (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    Matrix (Fin n → I) (Fin n → I) ℂ :=
  Matrix.toEuclideanLin.symm
    ((symSubspace I n).starProjection : EuclideanSpace ℂ (Fin n → I) →ₗ[ℂ] _)

/-- The range (support) of an operator on `H^{⊗n}`, a subspace of `H^{⊗n}`. -/
def opRange {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (X : Matrix (Fin n → I) (Fin n → I) ℂ) : Submodule ℂ (EuclideanSpace ℂ (Fin n → I)) :=
  LinearMap.range (Matrix.toEuclideanLin X)

/-- A density operator on `Sym^n(H)`: positive semidefinite, trace one, and supported on
(range contained in) the symmetric subspace. -/
def IsDensityOnSym {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (ρ : Matrix (Fin n → I) (Fin n → I) ℂ) : Prop :=
  IsDensity ρ ∧ opRange ρ ≤ symSubspace I n

/-- Partial trace `tr_k` over the last `k` of `n + k` subsystems:
`(tr_k X)(x, y) = ∑_{z ∈ I^k} X(x ++ z, y ++ z)`; the first `n` subsystems are kept. -/
def ptraceLast {I : Type*} [Fintype I] (n k : ℕ)
    (X : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ) : Matrix (Fin n → I) (Fin n → I) ℂ :=
  fun x y => ∑ z : Fin k → I, X (Fin.append x z) (Fin.append y z)

/-- Partial trace `tr_{K^{⊗N}}` on `(H ⊗ K)^{⊗N}`, `H = K = ℂ^I`: site `i` carries the pair
`(h_i, k_i) ∈ I × I` (first `H`, then `K`), and all `N` factors `K` are traced out:
`(tr_{K^{⊗N}} X)(x, y) = ∑_{z ∈ I^N} X((x_i, z_i)_i, (y_i, z_i)_i)`. -/
def ptraceK {I : Type*} [Fintype I] (N : ℕ)
    (X : Matrix (Fin N → I × I) (Fin N → I × I) ℂ) : Matrix (Fin N → I) (Fin N → I) ℂ :=
  fun x y => ∑ z : Fin N → I, X (fun i => (x i, z i)) (fun i => (y i, z i))

end RennerSymIndep


