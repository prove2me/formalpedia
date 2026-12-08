-- Prove2me | Definitions.hex_1d.hex_98.Def_NLTMGauged_Cone
-- name    : NLTMGauged_Cone
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:45.159477+00:00
-- url     : https://prove2.me/theorems/1d9883e6-c364-528e-8b28-baf6d9e324c6
-- title:
--   The modified complex E^j = C^j ⊕ C^{j−1}, δ_E(y, x) = (δy, y − ρy + δx) (Eqs. (89)-(91))
-- statement:
--   A cochain complex with coordinate bases over $F$ is given by dimensions and coboundary matrices $\delta^j:F^{\dim C^j}\to F^{\dim C^{j+1}}$. A coordinate-permuting automorphism $\rho$ acts in each degree by $(\rho x)_i=x_{\rho_j(i)}$ (the deck transformation permutes cells, Eq. (86)); `permMat` is its matrix. $E^{j+1}=C^{j+1}\oplus C^j$ and $\delta_E(y,x)=(\delta y,\ y-\rho y+\delta x)$ (Eq. (90)); `coneMat C ρ j` is the matrix of $\delta_E^{j+1}$ in block form $\begin{pmatrix}\delta^{j+1}&0\\1-P_\rho&\delta^j\end{pmatrix}$, and $\partial_{E,j+1}=(\delta^j_E)^T$ (Eq. (126)).
--
--   **Formalization Note** The projection $\pi$ of Eq. (91) is not needed by the statements that use this module.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Appendix B.3, Eqs. (89)-(91) and (126), p. 20 and p. 24

import Mathlib
import Definitions.hex_a4.hex_ec.Def_NLTMGauged_Expansion

/-!
# The modified complex `E` (the cone of `1 − ρ`, Eqs. (89)-(91))

arXiv:2609.40220v1, Appendix B.3, Eqs. (89)-(91), (126), p. 20 (PDF 22) and p. 24 (PDF 26).

A cochain complex with coordinate bases over `F` is given by its dimensions `dim j` and
coboundary matrices `d j : F^{dim j} → F^{dim (j+1)}`; `ρ` acts on each degree by a permutation
of the coordinates, `(ρ x)_i = x_{ρ_j(i)}` (as the deck transformation permutes cells, Eq. (86)).

`E^{j+1} = C^{j+1} ⊕ C^j` with `δ_E(y, x) = (δ y, y − ρ y + δ x)` (Eq. (90)); `coneMat C ρ j` is
the matrix of `δ_E^{j+1} : E^{j+1} → E^{j+2}` in the block form `[[δ^{j+1}, 0], [1 − P_ρ, δ^j]]`,
and the boundary maps are the transposes, `∂_{E,j+1} = (δ_E^j)ᵀ` (Eq. (126)).
-/

open Matrix

namespace NLTMGauged

/-- A cochain complex with coordinate bases over `F` (all degrees `j ≥ 0`). -/
structure CochainCx (F : Type) [Field F] where
  dim : ℕ → ℕ
  d : (j : ℕ) → Matrix (Fin (dim (j + 1))) (Fin (dim j)) F

/-- The permutation matrix `P_σ` with `(P_σ y)_i = y_{σ i}`. -/
def permMat {F : Type} [Field F] {m : ℕ} (σ : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i k => if k = σ i then 1 else 0

/-- The matrix of `δ_E^{j+1} : C^{j+1} ⊕ C^j → C^{j+2} ⊕ C^{j+1}`,
`(y, x) ↦ (δ y, y − ρ y + δ x)`. -/
def coneMat {F : Type} [Field F] (C : CochainCx F) (ρ : (j : ℕ) → Equiv.Perm (Fin (C.dim j)))
    (j : ℕ) :
    Matrix (Fin (C.dim (j + 2)) ⊕ Fin (C.dim (j + 1))) (Fin (C.dim (j + 1)) ⊕ Fin (C.dim j)) F :=
  Matrix.fromBlocks (C.d (j + 1)) 0 (1 - permMat (ρ (j + 1))) (C.d j)

end NLTMGauged


