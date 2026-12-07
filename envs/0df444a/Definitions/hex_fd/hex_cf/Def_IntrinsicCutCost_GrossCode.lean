-- Prove2me | Definitions.hex_fd.hex_cf.Def_IntrinsicCutCost_GrossCode
-- name    : IntrinsicCutCost_GrossCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:20.04193+00:00
-- url     : https://prove2.me/theorems/fdcf578f-ec1a-55a3-88fa-1e7cb55b2290
-- title:
--   The gross code $[[144,12,12]]$ and its half-torus cut
-- statement:
--   The gross code of Bravyi et al. has two species of data qubits on the cells $(i,j)$, $i\in\mathbb Z_{12}$, $j\in\mathbb Z_6$, of a $12\times6$ torus. With $x$ and $y$ the shifts of the first and second coordinate, $A=x^3+y+y^2$, $B=y^3+x+x^2$, $H_X=(A\,|\,B)$ and $H_Z=(B^T\,|\,A^T)$ (eq. (B.6)): the X check at $(i,j)$ acts on the species-0 qubits $(i+3,j),(i,j+1),(i,j+2)$ and the species-1 qubits $(i,j+3),(i+1,j),(i+2,j)$; the Z check at $(i,j)$ acts on the species-0 qubits $(i,j-3),(i-1,j),(i-2,j)$ and the species-1 qubits $(i-3,j),(i,j-1),(i,j-2)$. The 144 original checks (72 of each type, signs $+$) form a redundant list. The half-torus cut $U$ consists of both species in the columns $0\le i<6$.
--
--   This is the code and cut of Proposition 4.1.
--
--   **Formalization Note** Data qubits are indexed by (species, $i$, $j$) instead of the matrix column $72\cdot\text{species}+6i+j$; the checks are enumerated in an arbitrary fixed order. The platform definitions `BBCode_Setting` encode the same polynomials with other index conventions; this self-contained encoding avoids a conversion.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Section 4.1, p. 20; Appendix B.5, eq. (B.6), pp. 44-45

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

/-!
The gross code `[[144, 12, 12]]` of Bravyi et al. and its half-torus cut (Chu,
arXiv:2609.39705v2, Section 4.1, p. 20; Appendix B.5, eq. (B.6), pp. 44-45).

Cells `(i, j)` of the `12 × 6` torus, `i ∈ ℤ/12`, `j ∈ ℤ/6`; data qubits come in two species
(`Fin 2`).  With `x` shifting `i` and `y` shifting `j`, `A = x³ + y + y²`, `B = y³ + x + x²`,
`H_X = (A | B)`, `H_Z = (Bᵀ | Aᵀ)`: the X check at cell `(i, j)` acts on species-0 qubits
`(i+3, j), (i, j+1), (i, j+2)` and species-1 qubits `(i, j+3), (i+1, j), (i+2, j)`; the Z check
at `(i, j)` acts on species-0 qubits `(i, j−3), (i−1, j), (i−2, j)` and species-1 qubits
`(i−3, j), (i, j−1), (i, j−2)`.  All 144 original checks have sign `+`.
-/

noncomputable section

namespace IntrinsicCutCost

/-- Data qubits of the gross code: species × cell. -/
abbrev GrossQ := Fin 2 × ZMod 12 × ZMod 6

/-- Original check labels: Pauli type (`0` = X, `1` = Z) × cell. -/
abbrev GrossChk := Fin 2 × ZMod 12 × ZMod 6

/-- The species-0 and species-1 cells acted on by the check `c`. -/
def grossSupp (c : GrossChk) : Finset GrossQ :=
  let i := c.2.1
  let j := c.2.2
  if c.1 = 0 then
    {(0, i + 3, j), (0, i, j + 1), (0, i, j + 2), (1, i, j + 3), (1, i + 1, j), (1, i + 2, j)}
  else
    {(0, i, j - 3), (0, i - 1, j), (0, i - 2, j), (1, i - 3, j), (1, i, j - 1), (1, i, j - 2)}

/-- Binary vector of the original check `c` (X bits for X checks, Z bits for Z checks). -/
def grossBin (c : GrossChk) : BinVec GrossQ :=
  fun x => if x.1 ∈ grossSupp c ∧ (x.2 : ℕ) = (c.1 : ℕ) then 1 else 0

/-- The 144 original checks of the gross code as a signed list (all signs `+`), enumerated in
an arbitrary fixed order. -/
def grossList : PauliList GrossQ where
  r := Fintype.card GrossChk
  bin := fun j => grossBin ((Fintype.equivFin GrossChk).symm j)
  sign := fun _ => 0

/-- The half-torus cut: both species in the columns `0 ≤ i < 6`. -/
def grossHalf : Finset GrossQ := Finset.univ.filter fun x => (x.2.1.val) < 6

end IntrinsicCutCost

end


