-- Prove2me | Definitions.hex_3a.hex_63.Def_RennerSymIndep_IIDVectors
-- name    : RennerSymIndep_IIDVectors
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:34.991461+00:00
-- url     : https://prove2.me/theorems/3a637f5e-090c-5135-b2d2-3d917efb36c4
-- title:
--   One-dimensional projectors $\mathcal V$ and $\binom nm$-i.i.d. vectors in $\nu$
-- statement:
--   Let $\mathcal H=\mathbb C^I$.
--
--   - $\mathcal V$ is the set of one-dimensional projectors on $\mathcal H$: matrices $\nu$ with $\nu=\nu^\dagger$, $\nu^2=\nu$ and $\operatorname{rank}\nu=1$, with the subspace topology and its Borel $\sigma$-algebra (p. 6).
--   - $\nu^{\otimes m}\otimes\mathrm{id}^{\otimes n-m}$, with $\nu^{\otimes m}$ on the first $m$ factors: the matrix $(x,y)\mapsto\prod_{i\le m}\nu(x_i,y_i)\prod_{i>m}[x_i=y_i]$.
--   - A vector $\Psi\in\mathcal H^{\otimes n}$ is **$\binom nm$-i.i.d. in $\nu$** if there is a permutation $\pi\in S_n$ with $(\nu^{\otimes m}\otimes\mathrm{id}^{\otimes n-m})\pi\Psi=\pi\Psi$ (p. 6).
--   - $\mathrm{span}$ of all $\binom nm$-i.i.d. vectors in $\nu$: their complex linear span.
-- source:
--   R. Renner, Symmetry implies independence, arXiv:quant-ph/0703069v1, Appendix A, p. 6

import Mathlib
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace

set_option autoImplicit false

open scoped Matrix ComplexOrder
open MeasureTheory

/-!
# Rank-one projectors `V` and `(n m)`-i.i.d. vectors

Objects of *Symmetry implies independence* (R. Renner, arXiv:quant-ph/0703069v1, Appendix A,
p. 6). `H = ℂ^I`, `H^{⊗n} = EuclideanSpace ℂ (Fin n → I)`.

* `RankOneProj I = 𝒱`, the set of one-dimensional (orthogonal) projectors `ν` on `H`
  (`ν = ν†`, `ν² = ν`, `rank ν = 1`), with the subspace topology of the matrices and its Borel
  σ-algebra.
* `iidOp ν n m = ν^{⊗m} ⊗ id^{⊗(n−m)}`, with `ν^{⊗m}` on the first `m` tensor factors:
  entry `(x, y)` is `∏_{i<m} ν(xᵢ, yᵢ) · ∏_{i≥m} [xᵢ = yᵢ]` (for `m ≤ n`).
* `IsIIDIn ν n m Ψ`: `Ψ ∈ H^{⊗n}` is `(n m)`-i.i.d. in `ν`: there is `π ∈ S_n` with
  `(ν^{⊗m} ⊗ id^{⊗(n−m)}) πΨ = πΨ` (p. 6).
* `iidSpan ν n m`: the complex linear span of all `(n m)`-i.i.d. vectors in `ν`.
-/

noncomputable section

namespace RennerSymIndep

/-- The set `𝒱` of one-dimensional projectors on `H = ℂ^I`: Hermitian idempotent matrices of
rank one. -/
def RankOneProj (I : Type*) [Fintype I] [DecidableEq I] : Type _ :=
  {ν : Matrix I I ℂ // ν.IsHermitian ∧ ν * ν = ν ∧ ν.rank = 1}

instance (I : Type*) [Fintype I] [DecidableEq I] : TopologicalSpace (RankOneProj I) :=
  instTopologicalSpaceSubtype

/-- `𝒱` carries the Borel σ-algebra of its (subspace) topology. -/
instance (I : Type*) [Fintype I] [DecidableEq I] : MeasurableSpace (RankOneProj I) :=
  borel _

instance (I : Type*) [Fintype I] [DecidableEq I] : BorelSpace (RankOneProj I) :=
  ⟨rfl⟩

/-- The operator `ν^{⊗m} ⊗ id^{⊗(n−m)}` on `H^{⊗n}`, `ν^{⊗m}` acting on the first `m` factors:
entry `(x, y)` is `∏_{i < m} ν(xᵢ, yᵢ) · ∏_{i ≥ m} [xᵢ = yᵢ]`. -/
def iidOp {I : Type*} [DecidableEq I] (ν : Matrix I I ℂ) (n m : ℕ) :
    Matrix (Fin n → I) (Fin n → I) ℂ :=
  fun x y => ∏ i : Fin n,
    if (i : ℕ) < m then ν (x i) (y i) else if x i = y i then 1 else 0

/-- `Ψ ∈ H^{⊗n}` is `(n m)`-i.i.d. in `ν`: for some permutation `π ∈ S_n`,
`(ν^{⊗m} ⊗ id^{⊗(n−m)}) πΨ = πΨ`. -/
def IsIIDIn {I : Type*} [Fintype I] [DecidableEq I] (ν : Matrix I I ℂ) (n m : ℕ)
    (Ψ : EuclideanSpace ℂ (Fin n → I)) : Prop :=
  ∃ π : Equiv.Perm (Fin n),
    Matrix.toEuclideanLin (iidOp ν n m) (permLin π Ψ) = permLin π Ψ

/-- The space spanned by all `(n m)`-i.i.d. vectors in `ν`. -/
def iidSpan {I : Type*} [Fintype I] [DecidableEq I] (ν : Matrix I I ℂ) (n m : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n → I)) :=
  Submodule.span ℂ {Ψ | IsIIDIn ν n m Ψ}

end RennerSymIndep


