-- Prove2me | Definitions.hex_a8.hex_21.Def_OptLindbladSim_Model
-- name    : OptLindbladSim_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:39:12.979215+00:00
-- url     : https://prove2.me/theorems/a8218128-7be9-50cb-b454-6fa333c348c7
-- title:
--   Registers, stacked jump operator B, block and projected unitary encodings (Definition 1.1), oracle conditions (4)-(5), Ω = U_H ⊕ U_B ⊕ U_B†
-- statement:
--   Finite-dimensional Hilbert spaces are coordinate spaces over finite index types and linear maps are matrices. The Kraus-label register $E$ has $m+1$ levels indexed by `Fin (m+1)`; label $0$ is $|0\rangle_E$ and labels $1,\dots,m$ span $\mathcal H_L$.
--   - `stackB L` is $B=\sum_{k=1}^m|k\rangle_E\otimes L_k:\mathcal H_S\to\mathcal H_E\otimes\mathcal H_S$ (its label-$0$ rows vanish, so $\operatorname{ran}B\subseteq\mathcal H_L\otimes\mathcal H_S$); `alphaTot` is $\alpha=\alpha_H+\alpha_B^2$ of (6).
--   - `IsBlockEncoding o α U A` (Definition 1.1): $U$ is unitary on $\mathcal A\otimes\mathcal H$ and $(\langle0|\otimes I)U(|0\rangle\otimes I)=A/\alpha$, with $|0\rangle$ the basis state $o$ of the ancilla.
--   - `IsProjUnitaryEnc U ι_in ι_out α A` (Definition 1.1): $U$ unitary, $\iota_{\rm in},\iota_{\rm out}$ isometries and $\iota_{\rm out}^\dagger U\iota_{\rm in}=A/\alpha$ (normalization $\alpha$).
--   - `IsHermBlockEnc` is (4): $U_H=U_H^\dagger$, $U_H^2=I$, $(\langle0|_{A_H}\otimes I_S)U_H(|0\rangle_{A_H}\otimes I_S)=H/\alpha_H$; `IsJumpEnc` is (5): $U_B$ unitary and $(\langle0|_{A_B}\otimes P_L)U_B(|0\rangle_{A_B}|0\rangle_E\otimes I_S)=B/\alpha_B$.
--   - `Priv` is $\mathcal H_{\rm priv}=(\mathcal H_{A_H}\otimes\mathcal H_S)\oplus(\mathcal H_{A_B}\otimes\mathcal H_E\otimes\mathcal H_S)^{\oplus2}$ and `omega` is $\Omega=U_H\oplus U_B\oplus U_B^\dagger$.
--   - `lindApply H L X` is $\mathcal L(X)=-i[H,X]+\operatorname{Tr}_E(BXB^\dagger)-\tfrac12\{B^\dagger B,X\}$ (2) and `traceE` is $\operatorname{Tr}_E$.
--
--   **Formalization Note** The ancilla registers are finite types with a distinguished basis state (qubit registers are the instance used by the goals).
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Section 1.1, Definition 1.1, (2)-(6), pp. 3-4

import Definitions.hex_84.hex_a9.Def_LindbladQueryOptimal_Simulation_Core

/-!
Chen, Gao, Wang, Zhou, *Query-Optimal and Gate-Efficient Lindbladian Simulation*,
arXiv:2609.18757v2, Section 1.1, pp. 3-4: registers, the stacked jump operator `B`,
Definition 1.1 (block encodings and projected unitary encodings), the oracle conditions (4)-(5)
and the packaged oracle `Ω = U_H ⊕ U_B ⊕ U_B†`.

**Formalization Note** Hilbert spaces are coordinate spaces `ι → ℂ` over finite index types and
linear maps are matrices. The Kraus-label register `E` is indexed by `Fin (m+1)`, label `0` being
`|0⟩_E` and labels `1, …, m` spanning `H_L`. The ancilla registers `A_H`, `A_B` are finite types
with distinguished basis states `oH`, `oB` (the states `|0⟩_{A_H}`, `|0⟩_{A_B}`). Direct sums are
sum types. Operators on `X` are `Op X = Matrix X X ℂ` (published `LindbladQueryOptimal` core).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Matrix ComplexConjugate

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- The Kraus-label register `E`: `m+1` levels, label `0` is `|0⟩_E` (p. 3). -/
abbrev Lab (m : ℕ) := Fin (m + 1)

/-- `B = Σ_{k=1}^m |k⟩_E ⊗ L_k : H_S → H_E ⊗ H_S` (p. 3); the jump operator `L_k` is `L (k-1)`.
Its label-`0` rows vanish, so `ran B ⊆ H_L ⊗ H_S`. -/
def stackB {ι : Type} {m : ℕ} (L : Fin m → Op ι) : Matrix (Lab m × ι) ι ℂ :=
  fun x y => if h : x.1 = 0 then 0 else L (x.1.pred h) x.2 y

/-- The total normalization `α = α_H + α_B²` of (6). -/
def alphaTot (αH αB : ℝ) : ℝ := αH + αB ^ 2

/-- An isometry `V`: `V†V = I`. -/
def IsIsometry {a b : Type} [Fintype a] [DecidableEq b] (V : Matrix a b ℂ) : Prop :=
  Vᴴ * V = 1

/-- Definition 1.1, first part: `U` is an `(α, a, 0)`-block encoding of `A`, with the ancilla
register indexed by `Anc` and `|0⟩^{⊗a}` the basis state `o`:
`(⟨0| ⊗ I) U (|0⟩ ⊗ I) = A/α`. -/
def IsBlockEncoding {Anc ι : Type} [Fintype Anc] [Fintype ι] [DecidableEq Anc] [DecidableEq ι]
    (o : Anc) (α : ℝ) (U : Op (Anc × ι)) (A : Op ι) : Prop :=
  unitary U ∧ ∀ x y, U (o, x) (o, y) = A x y / α

/-- Definition 1.1, second part: `(U, ι_in, ι_out)` is a projected unitary encoding of `A/α`
(normalization `α`): `U` unitary, `ι_in`, `ι_out` isometries, `ι_out† U ι_in = A/α`. -/
def IsProjUnitaryEnc {W a b : Type} [Fintype W] [DecidableEq W] [DecidableEq a] [DecidableEq b]
    (U : Op W) (ιin : Matrix W a ℂ) (ιout : Matrix W b ℂ) (α : ℝ) (A : Matrix b a ℂ) : Prop :=
  unitary U ∧ IsIsometry ιin ∧ IsIsometry ιout ∧ ιoutᴴ * U * ιin = ((α : ℂ)⁻¹) • A

/-- Condition (4): `U_H` is a Hermitian `α_H`-block encoding of `H`:
`U_H = U_H†`, `U_H² = I`, `(⟨0|_{A_H} ⊗ I_S) U_H (|0⟩_{A_H} ⊗ I_S) = H/α_H`. -/
def IsHermBlockEnc {AH ι : Type} [Fintype AH] [Fintype ι] [DecidableEq AH] [DecidableEq ι]
    (oH : AH) (αH : ℝ) (UH : Op (AH × ι)) (H : Op ι) : Prop :=
  UH.IsHermitian ∧ UH * UH = 1 ∧ ∀ x y, UH (oH, x) (oH, y) = H x y / αH

/-- Condition (5): `U_B` is a unitary on `A_B ⊗ E ⊗ S` with
`(⟨0|_{A_B} ⊗ P_L) U_B (|0⟩_{A_B}|0⟩_E ⊗ I_S) = B/α_B`, `P_L = (I_E − |0⟩⟨0|_E) ⊗ I_S`. -/
def IsJumpEnc {AB ι : Type} [Fintype AB] [Fintype ι] [DecidableEq AB] [DecidableEq ι] {m : ℕ}
    (oB : AB) (αB : ℝ) (UB : Op (AB × Lab m × ι)) (L : Fin m → Op ι) : Prop :=
  unitary UB ∧ ∀ (k : Lab m) (x y : ι), k ≠ 0 → UB (oB, k, x) (oB, 0, y) = stackB L (k, x) y / αB

/-- The private space `H_priv = (H_{A_H} ⊗ H_S) ⊕ (H_{A_B} ⊗ H_E ⊗ H_S)^{⊕2}` (p. 14). -/
abbrev Priv (AH AB ι : Type) (m : ℕ) := (AH × ι) ⊕ ((AB × Lab m × ι) ⊕ (AB × Lab m × ι))

/-- The packaged oracle `Ω = U_H ⊕ U_B ⊕ U_B†` on `H_priv` (p. 4). -/
def omega {AH AB ι : Type} {m : ℕ} (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) :
    Op (Priv AH AB ι m) :=
  Matrix.fromBlocks UH 0 0 (Matrix.fromBlocks UB 0 0 UBᴴ)

/-- A superoperator given by its matrix on matrix units, applied to an operator
(the convention of the published `evolution`). -/
def superApply {a : Type} [Fintype a] (M : Op (a × a)) (X : Op a) : Op a :=
  fun i j => ∑ y : a × a, M (i, j) y * X y.1 y.2

/-- The Lindbladian (2), `L(ρ) = −i[H,ρ] + Tr_E(BρB†) − ½{B†B, ρ}`, applied to an operator. -/
def lindApply {a : Type} [Fintype a] [DecidableEq a] {m : ℕ} (H : Op a) (L : Fin m → Op a)
    (X : Op a) : Op a :=
  superApply (generator H L) X

/-- The partial trace `Tr_E` over the Kraus-label register. -/
def traceE {ι : Type} {m : ℕ} (X : Op (Lab m × ι)) : Op ι :=
  fun x y => ∑ k : Lab m, X (k, x) (k, y)

end OptLindbladSim


