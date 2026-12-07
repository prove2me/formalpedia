-- Prove2me | Definitions.hex_6d.hex_54.Def_CoupledLayerProduct_Tensor
-- name    : CoupledLayerProduct_Tensor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:57.857523+00:00
-- url     : https://prove2.me/theorems/6d542ef5-abcf-5726-8132-dda5f96b4931
-- title:
--   Coupled-layer construction: stacked system $\mathcal S_0$, terms $\alpha,\beta,\xi,\zeta,\mu,\nu$ and the tensor product code
-- statement:
--   Let $\mathrm{CSS}_1=(A_1\to Q_1\to B_1)$ and $\mathrm{CSS}_2=(A_2\to Q_2\to B_2)$ be CSS codes. The qubits are
--   $$Q=(A_1\otimes B_2)\oplus(Q_1\otimes Q_2)\oplus(B_1\otimes A_2),$$
--   on basis elements the disjoint union $A_1\times B_2\ \sqcup\ Q_1\times Q_2\ \sqcup\ B_1\times A_2$. Write $X_{u,w}$, $Z_{u,w}$ for single-qubit operators.
--
--   1. **Stacked system.** For each $q_2\in Q_2$ a layer $\mathrm{CSS}_1^{(q_2)}$ with stabilizers $a_1^{(q_2)}=\prod_{q_1\in a_1}X_{q_1,q_2}$ and $b_1^{(q_2)}=\prod_{q_1\in b_1}Z_{q_1,q_2}$, an X-ancilla with stabilizer $X_{a_1,b_2}$ for every $(a_1,b_2)$ and a Z-ancilla with stabilizer $Z_{b_1,a_2}$ for every $(b_1,a_2)$:
--   $$\mathcal S_0=\big\langle a_1^{(q_2)},\,b_1^{(q_2)},\,X_{a_1,b_2},\,Z_{b_1,a_2}\big\rangle.$$
--   2. **Code-switching terms.**
--   $$\alpha(q_1,a_2)=\prod_{b_1\ni q_1}X_{b_1,a_2}\prod_{q_2\in a_2}X_{q_1,q_2},\qquad \beta(q_1,b_2)=\prod_{a_1\ni q_1}Z_{a_1,b_2}\prod_{q_2\in b_2}Z_{q_1,q_2}.$$
--   3. **Remaining terms.**
--   $$\xi(a_1,q_2)=a_1^{(q_2)}\prod_{b_2\ni q_2}X_{a_1,b_2},\qquad \zeta(b_1,q_2)=b_1^{(q_2)}\prod_{a_2\ni q_2}Z_{b_1,a_2},$$
--   and, for $r\in\mathbb F_2^{A_1}$ and $m\in\mathbb F_2^{B_1}$ (used with X- resp. Z-metachecks of $\mathrm{CSS}_1$),
--   $$\mu(r,b_2)=\prod_{a_1\in r}X_{a_1,b_2},\qquad \nu(m,a_2)=\prod_{b_1\in m}Z_{b_1,a_2}.$$
--   4. **Tensor product code** $\mathrm{CSS}_1\otimes\mathrm{CSS}_2$: the cochain complex with $(C\otimes D)^k=\bigoplus_{i+j=k}C^i\otimes D^j$ and $\delta_{C\otimes D}=\delta_C\otimes\mathrm{id}+\mathrm{id}\otimes\delta_D$ (no signs in characteristic $2$), with X-checks $(A_1\otimes Q_2)\oplus(Q_1\otimes A_2)$, qubits $Q$ and Z-checks $(B_1\otimes Q_2)\oplus(Q_1\otimes B_2)$. Its X-stabilizers are $X(\delta^{-1}_{C\otimes D}(c))$ and its Z-stabilizers $Z((\delta^{0}_{C\otimes D})^{T}(c))$ for check basis elements $c$; the X- and Z-stabilizer spaces are their spans.
--
--   The terms of items 1-3 are given by the explicit products above; the check maps of item 4 are given independently, block by block, from the formula for $\delta_{C\otimes D}$, so that identifying the two is a statement and not a definition.
--
--   **Formalization Note** Every construction takes the code pair `C1 C2` as arguments, also when only one code enters the formula. A product of single-qubit operators $\prod_{u\in v}X_u$ is the vector $\sum_u v_u e_u$.
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Construction of Quantum Product Codes, arXiv:2603.08711v2, main text p. 1, Eq. (1) (PDF 1); main text p. 2 (PDF 2: S0, alpha, beta, xi, zeta); Supplementary Material Sec. II B, SM p. 6 (PDF 11: mu, nu); Definition 7, SM p. 3 (PDF 8); Fig. 1 (PDF 2)

import Mathlib
import Definitions.hex_bd.hex_90.Def_CoupledLayerProduct_Basic

set_option linter.unusedVariables false

/-!
The coupled-layer construction of the tensor product code (Zhang, Wei, Tantivasadakarn,
*Coupled-Layer Construction of Quantum Product Codes*, arXiv:2603.08711v2, main text pp. 1–3,
PDF 1–3; Supplementary Material Sec. II B, SM p. 6, PDF 11; Definition 7, SM p. 3, PDF 8).

Given CSS codes `CSS1 = (A1 → Q1 → B1)` and `CSS2 = (A2 → Q2 → B2)`, the qubits are
`(A1 × B2) ⊕ (Q1 × Q2) ⊕ (B1 × A2)` (Eq. (1)). This module defines the stacked system `S0`,
the code-switching terms `α, β`, the remaining terms `ξ, ζ, μ, ν` by the paper's explicit
products, and, separately, the check maps of the tensor product complex `CSS1 ⊗ CSS2`.
Every construction takes the code pair `C1 C2` as arguments, also where a formula reads only one
of them, so that all objects are indexed by the same pair.
-/

namespace CoupledLayerProduct

/-- The qubits `Q = (A1 ⊗ B2) ⊕ (Q1 ⊗ Q2) ⊕ (B1 ⊗ A2)` of Eq. (1), on basis elements. -/
abbrev Qubits (A1 Q1 B1 A2 Q2 B2 : Type*) := (A1 × B2) ⊕ (Q1 × Q2) ⊕ (B1 × A2)

/-- X-checks `A = (A1 ⊗ Q2) ⊕ (Q1 ⊗ A2)` of the tensor product code (Eq. (1)). -/
abbrev XChecks (A1 Q1 A2 Q2 : Type*) := (A1 × Q2) ⊕ (Q1 × A2)

/-- Z-checks `B = (B1 ⊗ Q2) ⊕ (Q1 ⊗ B2)` of the tensor product code (Eq. (1)). -/
abbrev ZChecks (Q1 B1 Q2 B2 : Type*) := (B1 × Q2) ⊕ (Q1 × B2)

variable {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]

/-- The single-qubit indicator of the ancilla `(a1, b2) ∈ A1 × B2`. -/
def eAB (a1 : A1) (b2 : B2) : Qubits A1 Q1 B1 A2 Q2 B2 → ZMod 2 :=
  Pi.single (Sum.inl (a1, b2)) 1

/-- The single-qubit indicator of the layer qubit `(q1, q2) ∈ Q1 × Q2`. -/
def eQQ (q1 : Q1) (q2 : Q2) : Qubits A1 Q1 B1 A2 Q2 B2 → ZMod 2 :=
  Pi.single (Sum.inr (Sum.inl (q1, q2))) 1

/-- The single-qubit indicator of the ancilla `(b1, a2) ∈ B1 × A2`. -/
def eBA (b1 : B1) (a2 : A2) : Qubits A1 Q1 B1 A2 Q2 B2 → ZMod 2 :=
  Pi.single (Sum.inr (Sum.inr (b1, a2))) 1


/-- The X-stabilizer `a1^(q2) = ∏_{q1 ∈ a1} X_{q1,q2}` of the layer `CSS1^(q2)`. -/
def layerX (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) (a1 : A1) (q2 : Q2) : Pauli (Qubits A1 Q1 B1 A2 Q2 B2) :=
  Xop (∑ q1, C1.hX a1 q1 • eQQ q1 q2)

/-- The Z-stabilizer `b1^(q2) = ∏_{q1 ∈ b1} Z_{q1,q2}` of the layer `CSS1^(q2)`. -/
def layerZ (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) (b1 : B1) (q2 : Q2) : Pauli (Qubits A1 Q1 B1 A2 Q2 B2) :=
  Zop (∑ q1, C1.hZ b1 q1 • eQQ q1 q2)

/-- The generators of the stacked system `S0 = ⟨a1^(q2), b1^(q2), X_{a1,b2}, Z_{b1,a2}⟩`
(main text p. 2, PDF 2): `n2` copies of `CSS1` and the single-qubit ancilla stabilizers. -/
def S0gens (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) : Set (Pauli (Qubits A1 Q1 B1 A2 Q2 B2)) :=
  Set.range (fun p : A1 × Q2 => layerX C1 C2 p.1 p.2) ∪
  Set.range (fun p : B1 × Q2 => layerZ C1 C2 p.1 p.2) ∪
  Set.range (fun p : A1 × B2 => Xop (eAB p.1 p.2)) ∪
  Set.range (fun p : B1 × A2 => Zop (eBA p.1 p.2))

/-- The stacked stabilizer group `S0` (modulo phase). -/
def S0 (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) : Submodule (ZMod 2) (Pauli (Qubits A1 Q1 B1 A2 Q2 B2)) :=
  Submodule.span (ZMod 2) (S0gens C1 C2)

/-- `α(q1, a2) := ∏_{b1 ∋ q1} X_{b1,a2} ∏_{q2 ∈ a2} X_{q1,q2}`. -/
def alpha (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) (q1 : Q1) (a2 : A2) : Pauli (Qubits A1 Q1 B1 A2 Q2 B2) :=
  Xop (∑ b1, C1.hZ b1 q1 • eBA b1 a2 + ∑ q2, C2.hX a2 q2 • eQQ q1 q2)

/-- `β(q1, b2) := ∏_{a1 ∋ q1} Z_{a1,b2} ∏_{q2 ∈ b2} Z_{q1,q2}`. -/
def beta (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) (q1 : Q1) (b2 : B2) : Pauli (Qubits A1 Q1 B1 A2 Q2 B2) :=
  Zop (∑ a1, C1.hX a1 q1 • eAB a1 b2 + ∑ q2, C2.hZ b2 q2 • eQQ q1 q2)

/-- `ξ(a1, q2) := a1^(q2) ∏_{b2 ∋ q2} X_{a1,b2}` (the product of Pauli operators is the sum). -/
def xi (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) (a1 : A1) (q2 : Q2) : Pauli (Qubits A1 Q1 B1 A2 Q2 B2) :=
  layerX C1 C2 a1 q2 + Xop (∑ b2, C2.hZ b2 q2 • eAB a1 b2)

/-- `ζ(b1, q2) := b1^(q2) ∏_{a2 ∋ q2} Z_{b1,a2}`. -/
def zeta (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) (b1 : B1) (q2 : Q2) : Pauli (Qubits A1 Q1 B1 A2 Q2 B2) :=
  layerZ C1 C2 b1 q2 + Zop (∑ a2, C2.hX a2 q2 • eBA b1 a2)

/-- `μ(r_X, b2) := ∏_{a1 ∈ r_X} X_{a1,b2}` (SM p. 6, PDF 11), for `r_X ∈ 𝔽₂^{A1}`. -/
def mu (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) (r : A1 → ZMod 2) (b2 : B2) : Pauli (Qubits A1 Q1 B1 A2 Q2 B2) :=
  Xop (∑ a1, r a1 • eAB a1 b2)

/-- `ν(m_Z, a2) := ∏_{b1 ∈ m_Z} Z_{b1,a2}` (SM p. 6, PDF 11), for `m_Z ∈ 𝔽₂^{B1}`. -/
def nu (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) (m : B1 → ZMod 2) (a2 : A2) : Pauli (Qubits A1 Q1 B1 A2 Q2 B2) :=
  Zop (∑ b1, m b1 • eBA b1 a2)

/-- The set `M = {α(q1, a2)} ∪ {β(q1, b2)}` of operators measured in the code switching. -/
def couplingSet (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) : Set (Pauli (Qubits A1 Q1 B1 A2 Q2 B2)) :=
  Set.range (fun p : Q1 × A2 => alpha C1 C2 p.1 p.2) ∪
  Set.range (fun p : Q1 × B2 => beta C1 C2 p.1 p.2)

/-- The coboundary `δ^{-1}_{C⊗D} = δ_C ⊗ id + id ⊗ δ_D` of the tensor product complex
(Definition 7, SM p. 3, PDF 8; Eq. (1), PDF 1) on an X-check basis element, as a vector on the
qubits: `δ(a1 ⊗ q2) = δ_X,1(a1) ⊗ q2 + a1 ⊗ δ_Z,2(q2)` and
`δ(q1 ⊗ a2) = δ_Z,1(q1) ⊗ a2 + q1 ⊗ δ_X,2(a2)` (no signs in characteristic 2).
Its image vectors are the X-stabilizers of `CSS1 ⊗ CSS2`. -/
def tensorXCheck (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) : XChecks A1 Q1 A2 Q2 → Qubits A1 Q1 B1 A2 Q2 B2 → ZMod 2
  | Sum.inl (a1, q2), Sum.inl (a1', b2) => if a1' = a1 then C2.hZ b2 q2 else 0
  | Sum.inl (a1, q2), Sum.inr (Sum.inl (q1, q2')) => if q2' = q2 then C1.hX a1 q1 else 0
  | Sum.inl _, Sum.inr (Sum.inr _) => 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr (q1, a2), Sum.inr (Sum.inl (q1', q2)) => if q1' = q1 then C2.hX a2 q2 else 0
  | Sum.inr (q1, a2), Sum.inr (Sum.inr (b1, a2')) => if a2' = a2 then C1.hZ b1 q1 else 0

/-- The matrix of `δ^0_{C⊗D} = δ_C ⊗ id + id ⊗ δ_D` (Definition 7) from qubits to Z-checks:
`tensorZCheck c ω` is the coefficient of the Z-check `c` in `δ^0(ω)`, where
`δ(a1 ⊗ b2) = δ_X,1(a1) ⊗ b2`, `δ(q1 ⊗ q2) = δ_Z,1(q1) ⊗ q2 + q1 ⊗ δ_Z,2(q2)` and
`δ(b1 ⊗ a2) = b1 ⊗ δ_X,2(a2)`. Read along a row, `tensorZCheck c` is `(δ^0)ᵀ(c)`, the
Z-stabilizer of the check `c`. -/
def tensorZCheck (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) : ZChecks Q1 B1 Q2 B2 → Qubits A1 Q1 B1 A2 Q2 B2 → ZMod 2
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl (b1, q2), Sum.inr (Sum.inl (q1, q2')) => if q2' = q2 then C1.hZ b1 q1 else 0
  | Sum.inl (b1, q2), Sum.inr (Sum.inr (b1', a2)) => if b1' = b1 then C2.hX a2 q2 else 0
  | Sum.inr (q1, b2), Sum.inl (a1, b2') => if b2' = b2 then C1.hX a1 q1 else 0
  | Sum.inr (q1, b2), Sum.inr (Sum.inl (q1', q2)) => if q1' = q1 then C2.hZ b2 q2 else 0
  | Sum.inr _, Sum.inr (Sum.inr _) => 0

/-- The X-stabilizer space of the tensor product code `CSS1 ⊗ CSS2`: the span of the image of
`δ^{-1}_{C⊗D}`. -/
def tensorXStab (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) : Submodule (ZMod 2) (Pauli (Qubits A1 Q1 B1 A2 Q2 B2)) :=
  Submodule.span (ZMod 2) (Set.range (fun c => Xop (tensorXCheck C1 C2 c)))

/-- The Z-stabilizer space of the tensor product code `CSS1 ⊗ CSS2`: the span of the image of
`(δ^0_{C⊗D})ᵀ`. -/
def tensorZStab (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) : Submodule (ZMod 2) (Pauli (Qubits A1 Q1 B1 A2 Q2 B2)) :=
  Submodule.span (ZMod 2) (Set.range (fun c => Zop (tensorZCheck C1 C2 c)))

end CoupledLayerProduct


