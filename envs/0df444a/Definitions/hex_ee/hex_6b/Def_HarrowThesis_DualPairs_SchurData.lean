-- Prove2me | Definitions.hex_ee.hex_6b.Def_HarrowThesis_DualPairs_SchurData
-- name    : HarrowThesis_DualPairs_SchurData
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:11:34.417287+00:00
-- url     : https://prove2.me/theorems/ee6b73ae-eaca-5a9a-a748-8c170e384380
-- title:
--   Schur and Specht matrices, Schur transforms, Young tableaux, Row(T), Col(T), the Young symmetrizer (5.23) and the symmetric subspace (5.26) (§§5.3–5.4)
-- statement:
--   On $(\mathbb C^d)^{\otimes n}$ (basis $|i_1\dots i_n\rangle$), $P(s)|i_1\rangle\cdots|i_n\rangle=|i_{s^{-1}(1)}\rangle\cdots|i_{s^{-1}(n)}\rangle$ (5.10) and $Q(U)=U^{\otimes n}$ (5.11). $\mathcal I_{d,n}$ is the set of partitions of $n$ into at most $d$ parts (p. 120). For $\lambda\in\mathcal I_{d,n}$, $\mathcal Q^d_\lambda$ is the Schur module (image of the Young operator on $(\mathbb C^d)^{\otimes n}$) with $q^d_\lambda(A)$ the restriction of $A^{\otimes n}$, and $\mathcal P_\lambda$ the Specht module with $p_\lambda(s)$; `qMat`, `pMat` are their matrices in fixed orthonormal bases.
--
--   A **Schur transform** (Eqs. (5.15)–(5.18)) is a unitary $U_{\rm Sch}$ from $(\mathbb C^d)^{\otimes n}$ onto $\bigoplus_{\lambda\in\mathcal I_{d,n}}\mathcal Q^d_\lambda\otimes\mathcal P_\lambda$ (basis $|\lambda,q_\lambda,p_\lambda\rangle$) with $U_{\rm Sch}Q(U)P(s)U_{\rm Sch}^\dagger=\bigoplus_\lambda q^d_\lambda(U)\otimes p_\lambda(s)$ for all $U\in\mathcal U_d$, $s\in\mathcal S_n$.
--
--   A **Young tableau** $T$ of shape $\lambda$ fills the $n$ boxes with $1,\dots,n$, each once, increasing from left to right and from top to bottom (p. 122). $\mathrm{Row}(T)$ ($\mathrm{Col}(T)$) are the permutations keeping every integer in its row (column). The **Young symmetrizer** (5.23) is $\Pi_{\lambda:T}=\frac{\dim\mathcal P_\lambda}{n!}\big(\sum_{c\in\mathrm{Col}(T)}\mathrm{sgn}(c)P(c)\big)\big(\sum_{r\in\mathrm{Row}(T)}P(r)\big)$. The **symmetric subspace** (5.26) of $(\mathbb C^{\alpha})^{\otimes n}$ is $\{|v\rangle:P(s)|v\rangle=|v\rangle\ \forall s\}$; `compress S X` is the operator $X$ restricted to the subspace $S$ (followed by the orthogonal projection onto $S$).
--
--   **Formalization Note.** $\mathcal I_{d,n}$, $P(s)$, $U^{\otimes n}$, $\mathcal Q^d_\lambda$, $q^d_\lambda$, $\mathcal P_\lambda$, $p_\lambda$ are the published `QAlgorithms.Schur` definitions (`Partition d n`, `tensorPermutation`, `piKron`, `schurModule`, `polynomialRepresentation`, `spechtSpace`, `spechtRepresentation`): the labelling of irreps by Young diagrams is the Young-symmetrizer labelling of §5.3.1. Tensor factors and integers $1,\dots,n$ are 0-based (`Fin n`); boxes are Mathlib cells (row, column). `permOp` is $P(s)$ for an arbitrary alphabet (used for $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ = alphabet `Fin dA × Fin dB`).
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, §5.3, Eqs. (5.10)–(5.11), (5.15)–(5.18), pp. 119–120; §5.3.1, Eq. (5.23), pp. 122–123; §5.4, Eq. (5.26), p. 124

import Mathlib
import Definitions.hex_b5.hex_a5.Def_QAlgorithms_Defs_SchurShapes
import Definitions.hex_25.hex_20.Def_QAlgorithms_Defs_TensorPermutationRepresentations
import Definitions.hex_92.hex_de.Def_QAlgorithms_Defs_GradientMethods
import Definitions.hex_f5.hex_05.Def_QAlgorithms_Defs_SpechtModules
import Definitions.hex_30.hex_0b.Def_QAlgorithms_Defs_SchurModules
import Definitions.hex_14.hex_8e.Def_QAlgorithms_Defs_SchurWeylDecomposition
set_option backward.isDefEq.respectTransparency.types false

/-!
# Schur transforms, Young tableaux, Young symmetrizers and the symmetric subspace —
# Harrow, arXiv:quant-ph/0512255v1, §5.3 (pp. 119–123) and §5.4 (p. 124)

p. 119, (5.10): `P(s)|i₁⟩ ⊗ ⋯ ⊗ |iₙ⟩ = |i_{s⁻¹(1)}⟩ ⊗ ⋯ ⊗ |i_{s⁻¹(n)}⟩`; (5.11): `Q(U) = U^{⊗n}`.
p. 120: `I_{d,n}` = partitions of `n` into `≤ d` parts (trailing zeros identified); they label the
irreps `(p_λ, P_λ)` of `S_n` and `(q^d_λ, Q^d_λ)` of `U_d`; (5.15)–(5.18): the Schur basis and
`U_Sch Q(U) P(s) U_Sch† = Σ_λ |λ⟩⟨λ| ⊗ q^d_λ(U) ⊗ p_λ(s)`.
pp. 122–123: a Young tableau `T` of shape `λ` fills the `n` boxes with `1, …, n`, each once,
increasing from left to right and from top to bottom; `Row(T)`, `Col(T)`; (5.23)
`Π_{λ:T} := (dim P_λ / n!) (Σ_{c∈Col(T)} sgn(c) P(c)) (Σ_{r∈Row(T)} P(r))`.
p. 124, (5.26): `W := ((ℂ^{d_A} ⊗ ℂ^{d_B})^{⊗n})^{S_n}`, with `(U_A, U_B) ↦ (U_A ⊗ U_B)^{⊗n}`.

Conventions. `I_{d,n}` is the published `QAlgorithms.Schur.Partition d n` (Young diagrams with `n`
cells and at most `d` rows; a diagram has no trailing zeros). `(ℂ^d)^{⊗n}` has basis `Fin n → Fin d`
(tensor factor `k` = index `k`, 0-based); `P(s)` is the published `tensorPermutation d n s`
(`|x⟩ ↦ |x ∘ s⁻¹⟩`, i.e. (5.10)); `U^{⊗n}` is the published `piKron n U`. The irreps are the
published Young-symmetrizer constructions: `Q^d_λ` = `schurModule λ` with action
`polynomialRepresentation λ U` (the restriction of `U^{⊗n}`), `P_λ` = `spechtSpace λ` (the Young left
ideal of `ℂ[S_n]`) with `spechtRepresentation λ s` (left multiplication). `qMat`, `pMat` are their
matrices in the standard orthonormal bases.
-/

open scoped Matrix

namespace HarrowThesis.DualPairs

open QAlgorithms QAlgorithms.Schur

attribute [local instance] Classical.propDecidable

/-- Dimension of the Schur module `Q^d_λ`. -/
noncomputable abbrev dimQ {d n : ℕ} (la : Partition d n) : ℕ :=
  Module.finrank ℂ (schurModule la)

/-- Dimension of the Specht module `P_λ`. -/
noncomputable abbrev dimP {d n : ℕ} (la : Partition d n) : ℕ :=
  Module.finrank ℂ (spechtSpace la)

/-- `q^d_λ(A)`: the matrix, in the standard orthonormal basis of `Q^d_λ`, of the action of `A^{⊗n}`
on the Schur module (`A` any `d × d` matrix; the thesis evaluates it on `A ∈ U_d`). -/
noncomputable def qMat {d n : ℕ} (la : Partition d n) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (dimQ la)) (Fin (dimQ la)) ℂ :=
  LinearMap.toMatrix (stdOrthonormalBasis ℂ (schurModule la)).toBasis
    (stdOrthonormalBasis ℂ (schurModule la)).toBasis (polynomialRepresentation la A)

/-- `p_λ(s)`: the matrix, in the standard orthonormal basis of `P_λ`, of the Specht action of `s`. -/
noncomputable def pMat {d n : ℕ} (la : Partition d n) (s : Equiv.Perm (Fin n)) :
    Matrix (Fin (dimP la)) (Fin (dimP la)) ℂ :=
  LinearMap.toMatrix (stdOrthonormalBasis ℂ (spechtSpace la)).toBasis
    (stdOrthonormalBasis ℂ (spechtSpace la)).toBasis (spechtRepresentation la s)

/-- The Schur basis labels `|λ⟩|q_λ⟩|p_λ⟩` (p. 120): `λ ∈ I_{d,n}`, `q_λ` a basis index of `Q^d_λ`,
`p_λ` a basis index of `P_λ`. -/
abbrev SchurIdx (d n : ℕ) :=
  Σ la : Partition d n, Fin (dimQ la) × Fin (dimP la)

/-- `U` is a **Schur transform** (Eqs. (5.15)–(5.18), p. 120): a unitary from `(ℂ^d)^{⊗n}` onto
`⊕_{λ∈I_{d,n}} Q^d_λ ⊗ P_λ` with `U Q(W) P(s) U† = ⊕_λ q^d_λ(W) ⊗ p_λ(s)` for every unitary
`W ∈ U_d` and every `s ∈ S_n`. -/
def IsSchurTransform (d n : ℕ) (U : Matrix (SchurIdx d n) (Fin n → Fin d) ℂ) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    ∀ W ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ s : Equiv.Perm (Fin n),
      U * (piKron n W * tensorPermutation d n s) * Uᴴ =
        Matrix.blockDiagonal' fun la : Partition d n =>
          Matrix.kronecker (qMat la W) (pMat la s)

/-- A **(standard) Young tableau** of shape `λ` (p. 122): a bijection `T` from the boxes of `λ` to
`{1, …, n}` (0-based: `Fin n`) increasing from left to right along rows and from top to bottom
along columns. Boxes are Mathlib cells `(row, column)`. -/
def IsYoungTableau (la : YoungDiagram) {n : ℕ} (T : la.cells ≃ Fin n) : Prop :=
  ∀ a b : la.cells,
    (a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b) ∧
    (a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b)

/-- `Row(T)` (p. 122): the permutations of `{1, …, n}` that permute the integers within each row of
`T`. -/
def rowGroup {la : YoungDiagram} {n : ℕ} (T : la.cells ≃ Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun s => ∀ k, (T.symm (s k)).val.1 = (T.symm k).val.1

/-- `Col(T)` (p. 122): the permutations that leave each integer in the same column of `T`. -/
def colGroup {la : YoungDiagram} {n : ℕ} (T : la.cells ≃ Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun s => ∀ k, (T.symm (s k)).val.2 = (T.symm k).val.2

/-- The **Young symmetrizer** (5.23), p. 123, on `(ℂ^d)^{⊗n}`:
`Π_{λ:T} = (dim P_λ / n!) (Σ_{c∈Col(T)} sgn(c) P(c)) (Σ_{r∈Row(T)} P(r))`. -/
noncomputable def youngSymmetrizer {d n : ℕ} (la : Partition d n) (T : la.val.cells ≃ Fin n) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ((dimP la : ℂ) / (n.factorial : ℂ)) •
    ((∑ c ∈ colGroup T, (((Equiv.Perm.sign c : ℤˣ) : ℤ) : ℂ) • tensorPermutation d n c) *
      (∑ r ∈ rowGroup T, tensorPermutation d n r))

/-- `λ ∈ I_{d,n}` viewed in `I_{d',n}` for `d ≤ d'` (same diagram). -/
def Partition.castLE {d d' n : ℕ} (h : d ≤ d') (la : Partition d n) : Partition d' n :=
  ⟨la.val, la.property.1, la.property.2.trans h⟩

/-- `P(s)` on `(ℂ^α)^{⊗n}` for an arbitrary finite alphabet `α` (5.10): `|x⟩ ↦ |x ∘ s⁻¹⟩` (the
published `tensorPermutation` is the case `α = Fin d`). -/
def permOp (α : Type*) [DecidableEq α] (n : ℕ) (s : Equiv.Perm (Fin n)) :
    Matrix (Fin n → α) (Fin n → α) ℂ :=
  Matrix.of fun y x => if y = x ∘ s.symm then 1 else 0

/-- The symmetric subspace (5.26), p. 124: `{|v⟩ ∈ (ℂ^α)^{⊗n} : P(s)|v⟩ = |v⟩ ∀ s ∈ S_n}`. -/
noncomputable def symSubspace (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n → α)) :=
  ⨅ s : Equiv.Perm (Fin n),
    LinearMap.ker (Matrix.toEuclideanLin (permOp α n s) - LinearMap.id)

/-- The operator `X` on the ambient space restricted to a subspace `S` (followed by the orthogonal
projection onto `S`; for an `X` leaving `S` invariant this is the restriction `X|_S`). -/
noncomputable def compress {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (X : Matrix ι ι ℂ) : Module.End ℂ S :=
  S.orthogonalProjectionOnto.toLinearMap.comp ((Matrix.toEuclideanLin X).comp S.subtype)

end HarrowThesis.DualPairs


