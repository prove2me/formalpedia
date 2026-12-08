-- Prove2me | Definitions.hex_28.hex_1b.Def_AutLimits_Constructions
-- name    : AutLimits_Constructions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:27:28.919219+00:00
-- url     : https://prove2.me/theorems/281b3a5d-a55a-580f-a55a-280641c28256
-- title:
--   $A_L(C)$, phantom codes, Constructions 1-2 (concatenated phantom CSS codes) and Construction 3 (complete-hypergraph CSS codes)
-- statement:
--   $A_L(C)=\{A:\mathrm{diag}(A,A^{-\top})\in\mathrm{Perm}_L(C)\}$ (Theorem 2); a phantom CSS basis has $A_L(C)=\mathrm{GL}(k,\mathbb F_2)$ (Ref. [25]). Construction 1 (Eq. (D25)): on $Q_p\times Q_s$, $C_x=\mathrm{rs}\begin{psmallmatrix}I\otimes H^s_x\\H^p_x\otimes L^s_x\end{psmallmatrix}$, $C_z$ likewise, $L_x=L^p_x\otimes L^s_x$, $L_z=L^p_z\otimes L^s_z$; Construction 2 (Eq. (D27)) on $Q_s\times Q_p$ with the roles exchanged. Construction 3: one qubit per $A\subseteq[k]$, $1\le|A|\le t$, no X-stabilizers, Z-stabilizers the parity constraints $z_A=\bigoplus_{i\in A}z_{\{i\}}$, logical basis $\bar Z_i=Z_{\{i\}}$, $\bar X_i=\prod_{A\ni i}X_A$ (D39), encoding $|x\rangle_L=\bigotimes_A|\oplus_{i\in A}x_i\rangle_A$ (D38).
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Appendices A-E (pp. 21-104)

import Mathlib
import Definitions.hex_82.hex_7a.Def_AutLimits_Unitary

set_option autoImplicit false

open Matrix

/-!
# Phantom codes and the code constructions of Appendix D

Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1: the group `A_L(C)` of Theorem 2
(p. 46), phantom codes (Ref. [25], Corollary 4, p. 53), Constructions 1-2 (concatenated phantom CSS
codes, Eqs. (D25), (D27), pp. 89-90) and Construction 3 (complete-hypergraph CSS codes, Eqs.
(D37)-(D39), p. 92).
-/

namespace AutLimits

/-- `diag(A, A⁻ᵀ) ∈ F₂^{2k × 2k}` for `A ∈ GL(k, F₂)` (Eq. (B41), p. 46). -/
def diagGL {k : ℕ} (A : GLk k) : BMat (Fin k) :=
  Matrix.fromBlocks (A : Matrix (Fin k) (Fin k) (ZMod 2)) 0 0
    ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ

/-- `A_L(C) := {A : diag(A, A⁻ᵀ) ∈ Perm_L(C)} ≤ GL(k, F₂)` (Theorem 2, p. 46); the preimage of a
subgroup under `A ↦ diag(A, A⁻ᵀ)` is a subgroup, written as the subgroup it generates. -/
def AL {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} {C : StabilizerCode Q k}
    (L : LogicalBasis C) : Subgroup (GLk k) :=
  Subgroup.closure {A | ∃ g ∈ PermL L, toBMat g = diagGL A}

/-- A CSS phantom code in the CSS logical basis `L` (Ref. [25]; Corollary 4, p. 53): qubit
permutations realize every logical CX, i.e. `A_L(C) = GL(k, F₂)`. -/
def IsPhantomBasis {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} {C : StabilizerCode Q k}
    (L : LogicalBasis C) : Prop :=
  IsCSSBasis L ∧ AL L = ⊤

/-- The Kronecker product of two vectors, `(b ⊗ c)(p, q) = b(p) c(q)`. -/
def kronVec {A B : Type} (b : A → ZMod 2) (c : B → ZMod 2) : A × B → ZMod 2 :=
  fun p => b p.1 * c p.2

/-- The unit vector `e_q`. -/
def unitVec {A : Type} [DecidableEq A] (q : A) : A → ZMod 2 := Pi.single q 1

/-- The binary label `(x | 0)`. -/
def xLabel {A : Type} (x : A → ZMod 2) : BVec A := Sum.elim x 0
/-- The binary label `(0 | z)`. -/
def zLabel {A : Type} (z : A → ZMod 2) : BVec A := Sum.elim 0 z

variable {Qp Qs : Type} [Fintype Qp] [DecidableEq Qp] [Fintype Qs] [DecidableEq Qs]

/-- **Construction 1** (p. 89, Eq. (D25)), X-stabilizer space: the row space of
`[I_{n_p} ⊗ H^s_x ; H^p_x ⊗ L^s_x]` on the qubits `Q_p × Q_s` (each outer qubit encoded into a
block of the inner `⟦n_s, 1⟧` code). -/
def c1Cx {k : ℕ} (Cp : CSSCode Qp k) (Cs : CSSCode Qs 1) (Ls : LogicalBasis Cs.toStabilizerCode) :
    Submodule (ZMod 2) (Qp × Qs → ZMod 2) :=
  Submodule.span (ZMod 2)
    ({v | ∃ q, ∃ a ∈ Cs.cx, v = kronVec (unitVec q) a} ∪
      {v | ∃ b ∈ Cp.cx, v = kronVec b (Lx Ls 0)})

/-- **Construction 1**, Z-stabilizer space: the row space of `[I_{n_p} ⊗ H^s_z ; H^p_z ⊗ L^s_z]`. -/
def c1Cz {k : ℕ} (Cp : CSSCode Qp k) (Cs : CSSCode Qs 1) (Ls : LogicalBasis Cs.toStabilizerCode) :
    Submodule (ZMod 2) (Qp × Qs → ZMod 2) :=
  Submodule.span (ZMod 2)
    ({v | ∃ q, ∃ a ∈ Cs.cz, v = kronVec (unitVec q) a} ∪
      {v | ∃ b ∈ Cp.cz, v = kronVec b (Lz Ls 0)})

/-- **Construction 1**, logical basis `L_x := L^p_x ⊗ L^s_x`, `L_z := L^p_z ⊗ L^s_z`. -/
def c1Basis {k : ℕ} {Cp : CSSCode Qp k} {Cs : CSSCode Qs 1} (Lp : LogicalBasis Cp.toStabilizerCode)
    (Ls : LogicalBasis Cs.toStabilizerCode) : Fin k ⊕ Fin k → BVec (Qp × Qs) :=
  Sum.elim (fun j => xLabel (kronVec (fun q => Lx Lp j q) (Lx Ls 0)))
    (fun j => zLabel (kronVec (fun q => Lz Lp j q) (Lz Ls 0)))

/-- **Construction 2** (p. 90, Eq. (D27)), X-stabilizer space: the row space of
`[I_{n_s} ⊗ H^p_x ; H^s_x ⊗ L^p_x]` on the qubits `Q_s × Q_p` (the `i`-th qubits of the `k` outer
`⟦n_s, 1⟧` blocks encoded into one block of the inner phantom code). -/
def c2Cx {k : ℕ} (Cs : CSSCode Qs 1) (Cp : CSSCode Qp k) (Lp : LogicalBasis Cp.toStabilizerCode) :
    Submodule (ZMod 2) (Qs × Qp → ZMod 2) :=
  Submodule.span (ZMod 2)
    ({v | ∃ s, ∃ a ∈ Cp.cx, v = kronVec (unitVec s) a} ∪
      {v | ∃ b ∈ Cs.cx, ∃ j, v = kronVec b (fun q => Lx Lp j q)})

/-- **Construction 2**, Z-stabilizer space: the row space of `[I_{n_s} ⊗ H^p_z ; H^s_z ⊗ L^p_z]`. -/
def c2Cz {k : ℕ} (Cs : CSSCode Qs 1) (Cp : CSSCode Qp k) (Lp : LogicalBasis Cp.toStabilizerCode) :
    Submodule (ZMod 2) (Qs × Qp → ZMod 2) :=
  Submodule.span (ZMod 2)
    ({v | ∃ s, ∃ a ∈ Cp.cz, v = kronVec (unitVec s) a} ∪
      {v | ∃ b ∈ Cs.cz, ∃ j, v = kronVec b (fun q => Lz Lp j q)})

/-- **Construction 2**, logical basis `L_x := L^s_x ⊗ L^p_x`, `L_z := L^s_z ⊗ L^p_z`. -/
def c2Basis {k : ℕ} {Cs : CSSCode Qs 1} {Cp : CSSCode Qp k} (Ls : LogicalBasis Cs.toStabilizerCode)
    (Lp : LogicalBasis Cp.toStabilizerCode) : Fin k ⊕ Fin k → BVec (Qs × Qp) :=
  Sum.elim (fun j => xLabel (kronVec (Lx Ls 0) (fun q => Lx Lp j q)))
    (fun j => zLabel (kronVec (Lz Ls 0) (fun q => Lz Lp j q)))

/-- The hyperedges `E = {A ⊆ [k] : 1 ≤ |A| ≤ t}` of the rank-`t` complete hypergraph on `[k]`
(Construction 3, Eq. (D37), p. 92); one physical qubit per hyperedge. -/
abbrev HEdge (k t : ℕ) := {A : Finset (Fin k) // 1 ≤ A.card ∧ A.card ≤ t}

/-- **Construction 3**, Z-stabilizer space: spanned by the parity constraints
`Z_A ∏_{i ∈ A} Z_{{i}}` for the non-vertex hyperedges `A ∈ E*` (`|A| ≥ 2`), i.e. the constraints
`z_A = ⊕_{i ∈ A} z_{{i}}`; equivalently by the weight-three stabilizers
`Z_A Z_{A \ {i_A}} Z_{{i_A}}` (p. 92). There are no X-stabilizers. -/
def c3Cz (k t : ℕ) : Submodule (ZMod 2) (HEdge k t → ZMod 2) :=
  Submodule.span (ZMod 2)
    {v | ∃ A : HEdge k t, 2 ≤ A.1.card ∧
      v = fun B => (if B = A then 1 else 0) + if ∃ i ∈ A.1, B.1 = {i} then 1 else 0}

/-- **Construction 3**, the CSS logical basis (D39): `Z̄_i = Z_{{i}}`, `X̄_i = ∏_{A ∋ i} X_A`. -/
def c3Basis (k t : ℕ) : Fin k ⊕ Fin k → BVec (HEdge k t) :=
  Sum.elim (fun i => xLabel fun A => if i ∈ A.1 then 1 else 0)
    (fun i => zLabel fun A => if A.1 = {i} then 1 else 0)

/-- **Construction 3**, the encoding (D38): `|x₁, …, x_k⟩_L = ⊗_{A ∈ E} |⊕_{i ∈ A} x_i⟩_A`. -/
def c3Enc (k t : ℕ) : Matrix (Ket (HEdge k t)) (Ket (Fin k)) ℂ :=
  Matrix.of fun a x => if a = (fun A => ∑ i ∈ A.1, x i) then 1 else 0

end AutLimits


