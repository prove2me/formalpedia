-- Prove2me | Definitions.hex_e2.hex_86.Def_SwapSchur_Basic
-- name    : SwapSchur_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:12.589957+00:00
-- url     : https://prove2.me/theorems/e2867c01-e958-5109-bac7-b47a8849100b
-- title:
--   Qudit registers, permutation operators, antisymmetric projectors, partial traces, the column layout and the representative state |ϕ_λ⟩
-- statement:
--   The $n$-qudit register has basis $\mathrm{Fin}\,n\to\mathrm{Fin}\,d$ (qudits are $0$-based; the paper's qudit $i\in[n]$ is position $i-1$).
--
--   - $P_\pi|x\rangle=|x\circ\pi^{-1}\rangle$ (the published `tensorPermutation`); $P_{(i\,j)}$ is the SWAP of qudits $i,j$; $\Pi^\pm_{ij}=(I\pm P_{(i\,j)})/2$ are the SWAP-test projectors.
--   - $\Pi^-_S=\frac1{|S|!}\sum_{\pi\in\mathrm{Sym}(S)}\mathrm{sgn}(\pi)P_\pi$ (Eq. (A1)) for a set $S$ of qudits, identity elsewhere.
--   - The twirl $\mathcal T(\rho)=\frac1{n!}\sum_\pi P_\pi\rho P_\pi^\dagger$; $U^{\otimes n}$; SU($d$)-invariance $[X,U^{\otimes n}]=0$ for all $U\in SU(d)$; density matrices; the trace norm.
--   - The partial trace $\mathrm{Tr}_{\bar S}$ keeping the qudits in $S$; $A\otimes I_{\bar S}$; $A\otimes B$ across $S$ and $S^c$; operators on $|S|$ qudits transported to $S$ (qudits listed increasingly); the $\mu$-isotypic projector of the qudits in $S$.
--   - The column layout of a Young diagram $\lambda$: column $c$ occupies the consecutive positions $\sum_{j<c}\lambda'_j,\dots,\sum_{j\le c}\lambda'_j-1$; each position has a row and a column; $C_T$, $R_T$ are the column and row stabilizers of this column-reading tableau.
--   - $|0\wedge\cdots\wedge(k-1)\rangle=\frac1{\sqrt{k!}}\sum_{\pi\in S_k}\mathrm{sgn}(\pi)|\pi(0),\dots,\pi(k-1)\rangle$ (Eq. (10)) and the representative state $|\phi_\lambda\rangle=\bigotimes_i|0\wedge\cdots\wedge(\lambda'_i-1)\rangle$ (Eq. (9)), columns as consecutive blocks.
--   - $\lambda\setminus\lambda'_1$ (first column removed); the column projector $M_\lambda=\Pi^-_{S_r}\cdots\Pi^-_{S_1}$ (Eq. (A19)); $m(n,\lambda)=\dim P_\lambda$.
--
--   **Formalization Note** $\Pi_\lambda$ is the published central idempotent (`isotypicProjector`), never defined through $|\phi_\lambda\rangle$. $|\psi_\lambda\rangle,|\eta_\lambda\rangle$ are not defined: every statement about them is written basis-free (subspaces such as $\mathrm{span}\{U^{\otimes n}|\phi_\lambda\rangle\}=Q^d_\lambda\otimes\mathrm{span}\{|\eta_\lambda\rangle\}$).
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Sec. II (pp. 2-4, Eqs. (2)-(10)), Sec. II C (Eq. (16)), Appendix A 1 (p. 22, Eq. (A1)), Eqs. (A17)-(A19) (pp. 23-24)

import Mathlib
import Definitions.hex_14.hex_8e.Def_QAlgorithms_Defs_SchurWeylDecomposition

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# Qudit registers, permutation operators, antisymmetric projectors, partial traces

Brahmachari, Jakab, Pfister, Marvian, *Unitary Schur Sampling of Qudits via Random SWAP Tests:
Hunt for Antisymmetry*, arXiv:2610.02103v1, Sec. II (pp. 2-4, Eqs. (2)-(10)), Sec. II C (Eq. (16)),
Appendix A 1 (p. 22, Eq. (A1)).

Conventions (fixed for the whole mission).
* Qudits are `0`-based: the `n`-qudit register has computational basis `Fin n → Fin d`
  (`Cfg n d`), the paper's qudit `i ∈ [n] = {1, …, n}` is `⟨i - 1, _⟩ : Fin n`. Lemma 1 and
  Lemmas 7-9 of the paper are already `0`-based.
* A subsystem is a `Finset` of qudits; operators on a subsystem `S` live on `{i // i ∈ S} → Fin d`.
* `P π` is the published `QAlgorithms.Schur.tensorPermutation d n π`, `|x⟩ ↦ |x ∘ π⁻¹⟩` (qudit `i`
  moves to position `π i`); `permOpG` is the same formula on any finite index type.
* Partitions `λ ⊢ n` with at most `d` rows are the published `QAlgorithms.Schur.Partition d n`
  (a Mathlib `YoungDiagram` with `n` cells and first column of length `≤ d`); `Π_λ` is the
  published `isotypicProjector λ = (dim P_λ / n!) Σ_π χ_λ(π⁻¹) P_π`, the projector onto the
  `λ`-isotypic component (central idempotent; no Schur transform is chosen).
-/

namespace SwapSchur

open QAlgorithms.Schur

/-- Computational basis of `n` qudits of local dimension `d`. -/
abbrev Cfg (n d : ℕ) := Fin n → Fin d

/-- Operators on `n` qudits. -/
abbrev Op (n d : ℕ) := Matrix (Cfg n d) (Cfg n d) ℂ

/-- Vectors of `n` qudits. -/
abbrev Vec (n d : ℕ) := Cfg n d → ℂ

/-- Operators on the qudits indexed by an arbitrary finite type `ι`. -/
abbrev GOp (ι : Type) (d : ℕ) := Matrix (ι → Fin d) (ι → Fin d) ℂ

variable {d : ℕ}

/-- The permutation operator `P_π |x⟩ = |x ∘ π⁻¹⟩` on the qudits indexed by `ι`. -/
def permOpG {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (π : Equiv.Perm ι) : GOp ι d :=
  Matrix.of fun y x => if y = x ∘ π.symm then 1 else 0

/-- `P_π` on `n` qudits: the published `tensorPermutation`. -/
abbrev P (n d : ℕ) (π : Equiv.Perm (Fin n)) : Op n d := tensorPermutation d n π

/-- The transposition operator `P_{(i j)}` (the SWAP of qudits `i` and `j`). -/
def swapOp {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (i j : ι) : GOp ι d := permOpG d (Equiv.swap i j)

/-- Eq. (A1): the projector onto the fully antisymmetric subspace of the qudits in `S`,
`Π⁻_S = (1/|S|!) Σ_{π ∈ Sym(S)} sgn(π) P_π`, as an operator on all qudits (identity outside `S`).
`Sym(S)` is the set of permutations fixing every qudit outside `S`. It is `0` when `|S| > d`. -/
def antisymOn {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (S : Finset ι) : GOp ι d :=
  ((S.card.factorial : ℂ)⁻¹) •
    ∑ π ∈ (Finset.univ.filter fun π : Equiv.Perm ι => ∀ i, i ∉ S → π i = i),
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) • permOpG d π

/-- The SWAP-test projectors `Π^± = (I ± P_{(i j)})/2` on qudits `i, j` (Sec. II B, p. 4). -/
def symPair {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (i j : ι) : GOp ι d :=
  (1 / 2 : ℂ) • (1 + swapOp d i j)

/-- `Π⁻_{ij} = (I − P_{(i j)})/2`. -/
def antiPair {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (i j : ι) : GOp ι d :=
  (1 / 2 : ℂ) • (1 - swapOp d i j)

/-- Eq. (6): the permutation twirl `T(ρ) = (1/|Sym(ι)|) Σ_π P_π ρ P_π†` (`1/n!` for `n` qudits). -/
def twirl {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : GOp ι d) : GOp ι d :=
  ((Fintype.card (Equiv.Perm ι) : ℂ)⁻¹) •
    ∑ π : Equiv.Perm ι, permOpG d π * ρ * (permOpG d π)ᴴ

/-- The collective action `U^{⊗ι}` of a single-qudit matrix `U`. -/
def tensorPow {ι : Type} [Fintype ι] (U : Matrix (Fin d) (Fin d) ℂ) : GOp ι d :=
  Matrix.of fun y x => ∏ i, U (y i) (x i)

/-- Eq. (7): `X` is SU(d)-invariant, `[X, U^{⊗n}] = 0` for every `U ∈ SU(d)`. -/
def IsSUInvariant {ι : Type} [Fintype ι] [DecidableEq ι] (X : GOp ι d) : Prop :=
  ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, X * tensorPow (ι := ι) U = tensorPow (ι := ι) U * X

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensity {κ : Type} [Fintype κ] (ρ : Matrix κ κ ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The trace norm `‖X‖₁ = Σ_i √(eigenvalue_i(X†X))`. -/
def traceNorm {κ : Type} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- The outer product `|v⟩⟨v|`. -/
def proj {κ : Type} (v : κ → ℂ) : Matrix κ κ ℂ := Matrix.of fun a b => v a * star (v b)

/-- Glue an assignment on `S` and one on its complement into a configuration of all qudits. -/
def glue {ι : Type} [DecidableEq ι] (S : Finset ι) (a : {i // i ∈ S} → Fin d)
    (b : {i // i ∉ S} → Fin d) : ι → Fin d :=
  fun i => if h : i ∈ S then a ⟨i, h⟩ else b ⟨i, h⟩

/-- The partial trace keeping the qudits in `S`, `Tr_{S̄}(X)`, an operator on `S`. -/
def ptraceKeep {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (X : GOp ι d) :
    GOp {i // i ∈ S} d :=
  Matrix.of fun a a' => ∑ b : ({i // i ∉ S} → Fin d), X (glue S a b) (glue S a' b)

/-- `A ⊗ I_{S̄}`: an operator `A` on the qudits of `S`, identity on the other qudits. -/
def embedOn {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (A : GOp {i // i ∈ S} d) :
    GOp ι d :=
  Matrix.of fun y x =>
    if (∀ i, i ∉ S → y i = x i) then A (fun i => y i.1) (fun i => x i.1) else 0

/-- `A ⊗ B` for `A` on the qudits of `S` and `B` on the qudits of `Sᶜ`. -/
def kronSplit {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (A : GOp {i // i ∈ S} d)
    (B : GOp {i // i ∈ Sᶜ} d) : GOp ι d :=
  Matrix.of fun y x => A (fun i => y i.1) (fun i => x i.1) * B (fun i => y i.1) (fun i => x i.1)

/-- The identification `(Fin |S| → Fin d) ≃ (S → Fin d)` listing the qudits of `S` in increasing
order. -/
def cfgEquiv {n : ℕ} (d : ℕ) (S : Finset (Fin n)) : (Fin S.card → Fin d) ≃ ({i // i ∈ S} → Fin d) :=
  Equiv.arrowCongr (S.orderIsoOfFin rfl).toEquiv (Equiv.refl (Fin d))

/-- An operator on `|S|` qudits transported to the qudits of `S` (listed in increasing order). -/
def onSubset {n : ℕ} (S : Finset (Fin n)) (X : Op S.card d) : GOp {i // i ∈ S} d :=
  Matrix.reindex (cfgEquiv d S) (cfgEquiv d S) X

/-- The `µ`-isotypic projector of the qudits in `S` (`µ ⊢ |S|`), the published isotypic
projector of `|S|` qudits transported to `S`. -/
def isoProjOn {n : ℕ} (S : Finset (Fin n)) (μ : Partition d S.card) : GOp {i // i ∈ S} d :=
  onSubset S (isotypicProjector μ)

/-- The first `k` qudits `{0, …, k − 1}` (the paper's `{1, …, k}`). -/
def firstK (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < k

/-! ## Column layout of a Young diagram and the representative state `|ϕ_λ⟩` -/

/-- `Σ_{j < c} λ'_j`: the first position of column `c` when the columns of `λ` are laid out as
consecutive blocks of qudits (column `0` on the first `λ'_1` qudits, …). -/
def colOffset (μ : YoungDiagram) (c : ℕ) : ℕ := ∑ j ∈ Finset.range c, μ.colLen j

/-- The column (`0`-based) holding position `p` in the column layout. -/
def colOf (μ : YoungDiagram) (p : ℕ) : ℕ :=
  ((Finset.range (μ.rowLen 0)).filter fun c => colOffset μ (c + 1) ≤ p).card

/-- The row (`0`-based) holding position `p` in the column layout. -/
def rowOf (μ : YoungDiagram) (p : ℕ) : ℕ := p - colOffset μ (colOf μ p)

/-- Column `c` of the layout, as a set of qudits: `S_{c+1}` of Eq. (A17). -/
def colBlock {n : ℕ} (μ : YoungDiagram) (c : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p => colOf μ p.val = c

/-- The column lengths `λ'_1, λ'_2, …, λ'_r` of `λ` (`r = λ_1`), the list `L` of Algorithm 2. -/
def colList (μ : YoungDiagram) : List ℕ := (List.range (μ.rowLen 0)).map μ.colLen

/-- The column stabilizer `C_T` of the column-reading tableau (permutations preserving the column
of every position). -/
def colStab (n : ℕ) (μ : YoungDiagram) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ p, colOf μ (σ p).val = colOf μ p.val

/-- The row stabilizer `R_T` of the column-reading tableau. -/
def rowStab (n : ℕ) (μ : YoungDiagram) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ p, rowOf μ (σ p).val = rowOf μ p.val

/-- Eq. (10): the normalized totally antisymmetric state `|0 ∧ 1 ∧ ⋯ ∧ (k − 1)⟩ =
(1/√k!) Σ_{π ∈ S_k} sgn(π) |π(0), …, π(k − 1)⟩` on `k` qudits. -/
def wedgeVec (k d : ℕ) : Vec k d := fun x =>
  ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin k),
      if (∀ i, ((x i : ℕ) = (σ i : ℕ))) then (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) else 0

/-- Eqs. (9)-(10): the representative state `|ϕ_λ⟩ = ⊗_{i=1}^r |0 ∧ 1 ∧ ⋯ ∧ (λ'_i − 1)⟩`, columns
as consecutive blocks of qudits. Expanded: `(Π_c √(λ'_c!))⁻¹ Σ_{σ ∈ C_T} sgn(σ) |w ∘ σ⟩`, where
`w(p)` is the row of position `p`; the coefficient of `|x⟩` is read off with `x(p) = row(σ p)`.
Only the column lengths of `μ` enter (it is used for diagrams with `n` cells). -/
def repState (n d : ℕ) (μ : YoungDiagram) : Vec n d := fun x =>
  ((∏ c ∈ Finset.range (μ.rowLen 0), Real.sqrt ((μ.colLen c).factorial : ℝ) : ℝ) : ℂ)⁻¹ *
    ∑ σ ∈ colStab n μ,
      if (∀ p, ((x p : ℕ) = rowOf μ (σ p).val)) then (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) else 0

/-- `λ \ λ'_1`: the Young diagram obtained by removing the first column (cells `(i, j)` with
`(i, j + 1) ∈ λ`, shifted one column to the left). -/
def dropFirstCol (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.filter fun c => (c.1, c.2 + 1) ∈ μ
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, YoungDiagram.mem_cells] at ha ⊢
    refine ⟨μ.isLowerSet hba ha.1, ?_⟩
    exact μ.isLowerSet (Prod.mk_le_mk.2 ⟨hba.1, Nat.add_le_add_right hba.2 1⟩) ha.2

/-- Eq. (A19): `M_λ := Π⁻_{S_r} ⋯ Π⁻_{S_2} Π⁻_{S_1}`, the product of the antisymmetric projectors
of the columns of `λ` in the column layout. -/
def colProj (n d : ℕ) (μ : YoungDiagram) : Op n d :=
  ((List.range (μ.rowLen 0)).reverse.map fun c => antisymOn d (colBlock (n := n) μ c)).prod

/-- `m(n, λ) = dim P_λ`, the dimension of the published Specht module. -/
def multDim {n : ℕ} (μ : Partition d n) : ℕ := Module.finrank ℂ (spechtSpace μ)

end SwapSchur


