-- Prove2me | Definitions.hex_ca.hex_0b.Def_ApproxDegradable_Choi
-- name    : ApproxDegradable_Choi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:26.059651+00:00
-- url     : https://prove2.me/theorems/ca0bb621-54a0-5188-a5b1-b11ceddb8453
-- title:
--   Choi operator $J(\Phi)$, the map $\Xi_X$ of a Choi operator $X$, and $X\mapsto J(\Xi_X\circ\Phi)$
-- statement:
--   - **Choi operator** (p. 3): $J(\Phi)=\sum_{i,j}\Phi(E_{ij})\otimes E_{ij}\in S(B\otimes A)$ (unnormalized), $J(\Phi)_{(k,i),(l,j)}=\Phi(E_{ij})_{kl}$.
--   - **Map of a Choi operator**: for $X\in S(E\otimes B)$, $\Xi_X(\sigma)=\operatorname{tr}_B\big(X(1_E\otimes\sigma^\top)\big)$, i.e. $\Xi_X(\sigma)_{ee'}=\sum_{j,j'}X_{(e,j),(e',j')}\sigma_{jj'}$ (p. 3); $\Xi_{J(\Xi)}=\Xi$ for every channel $\Xi$.
--   - $L_\Phi(X)=J(\Xi_X\circ\Phi)=\sum_{i,j}\Xi_X(\Phi(E_{ij}))\otimes E_{ij}\in S(E\otimes A)$, the term $J(\Xi\circ\Phi)$ of (23)-(24) as a function of the variable $X=J(\Xi)$.
--
--   **Formalization Note** Index order is output first ($B\times A$, $E\times B$, $E\times A$), as $J(\Phi)\in S(B\otimes A)$ on p. 3. No junk values.
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, p. 3 and p. 10, Eq. (23)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
Sutter, Scholz, Winter, Renner, *Approximate Degradable Quantum Channels*, arXiv:1412.0980v3,
p. 3: "The Choi-Jamiołkowski representation of the channel Φ : S(A) → S(B) is the operator
J(Φ) ∈ S(B ⊗ A) that is defined as J(Φ) := |A| (Φ ⊗ I_A)(|Ω⟩⟨Ω|) = ∑_{1≤i,j≤|A|} Φ(E_ij) ⊗ E_ij
… Φ is completely positive if and only if J(Φ) ≥ 0 and … trace-preserving if and only if
tr_B(J(Φ)) = 1_A. Using the Choi-Jamiołkowski representation, the action of the channel Φ can be
written as Φ(ρ) = tr_A(J(Φ)(id_B ⊗ ρ^⊤))"; p. 10, Eq. (23): the variable `J(Ξ)` and the term
`J(Ξ ∘ Φ)`.
-/

open Matrix

namespace ApproxDegradable

/-- The (unnormalized) Choi operator `J(Φ) = ∑_{i,j} Φ(E_ij) ⊗ E_ij ∈ S(B ⊗ A)` (p. 3), indexed by
`b × a` (output first): `J(Φ)_{(k,i),(l,j)} = Φ(E_ij)_{k,l}`. -/
def choi {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : WildeQIT.QChannel a b) :
    Matrix (b × a) (b × a) ℂ :=
  Matrix.of fun p q => N.apply (Matrix.single p.2 q.2 1) p.1 q.1

/-- The linear map `Ξ_X : S(B) → S(E)` whose Choi operator is `X ∈ S(E ⊗ B)`, by the formula of
p. 3, `Ξ_X(σ) = tr_B(X (1_E ⊗ σ^⊤))`: `Ξ_X(σ)_{e,e'} = ∑_{j,j'} X_{(e,j),(e',j')} σ_{j,j'}`.
For `X = J(Ξ)` of a channel `Ξ`, `Ξ_X = Ξ`. -/
def mapOfChoi {b e : Type} [Fintype b] (X : Matrix (e × b) (e × b) ℂ) (σ : Matrix b b ℂ) :
    Matrix e e ℂ :=
  Matrix.of fun i i' => ∑ j, ∑ j', X (i, j) (i', j') * σ j j'

/-- `L_Φ(X) := J(Ξ_X ∘ Φ) = ∑_{i,j} Ξ_X(Φ(E_ij)) ⊗ E_ij ∈ S(E ⊗ A)`, the Choi operator of the
composition of `Φ` with the map `Ξ_X` of Choi operator `X` (the term `J(Ξ ∘ Φ)` of (23)-(24)
written as a function of the variable `X = J(Ξ)`). -/
def choiComp {a b e : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : WildeQIT.QChannel a b)
    (X : Matrix (e × b) (e × b) ℂ) : Matrix (e × a) (e × a) ℂ :=
  Matrix.of fun p q => mapOfChoi X (N.apply (Matrix.single p.2 q.2 1)) p.1 q.1

end ApproxDegradable


