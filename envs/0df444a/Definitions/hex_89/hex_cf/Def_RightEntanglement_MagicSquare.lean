-- Prove2me | Definitions.hex_89.hex_cf.Def_RightEntanglement_MagicSquare
-- name    : RightEntanglement_MagicSquare
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:56.41741+00:00
-- url     : https://prove2.me/theorems/89cf353c-f830-5f31-81f3-e4c7182dfae0
-- title:
--   The Mermin–Peres square, Magic-Square answers, spectral projections and the vectors $|r_y\rangle$, $|c_x\rangle$
-- statement:
--   The **Mermin–Peres square** (3) on $\mathbb C^2\otimes\mathbb C^2$:
--   $$\begin{array}{c|ccc} & C_1 & C_2 & C_3\\\hline R_1 & Z\otimes I & I\otimes Z & Z\otimes Z\\ R_2 & I\otimes X & X\otimes I & X\otimes X\\ R_3 & Z\otimes X & X\otimes Z & Y\otimes Y\end{array}$$
--   Column parities $\kappa_1=\kappa_2=+1$, $\kappa_3=-1$ (4). Valid answers to $R_i$ are $s\in\{\pm1\}^3$ with $s_1s_2s_3=+1$, to $C_j$ are $t$ with $t_1t_2t_3=\kappa_j$. The joint-eigenbasis measurement of row $i$ has effects $\Pi^{\mathrm{row}\,i}_s=\prod_k(I+s_kM_{ik})/2$, of column $j$ the effects $\Pi^{\mathrm{col}\,j}_t=\prod_k(I+t_kM_{kj})/2$.
--
--   Distinguished answers (5): $r_0=c_0=(+1,+1,+1)$, $r_1=c_1=(+1,-1,-1)$ (for $R_1$, resp. $C_1$), with vectors (6) $|r_0\rangle=|00\rangle$, $|r_1\rangle=|01\rangle$, $|c_0\rangle=|0+\rangle$, $|c_1\rangle=|0-\rangle$, so $\sqrt2\langle c_x|r_y\rangle=(-1)^{xy}$ (7). Also $s_{xy}=(-1)^{xy}$.
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Section 2.2, p. 7, Eqs. (3)-(7)

import Mathlib

open scoped Matrix Kronecker

namespace RightEntanglement

/-!
# The Mermin-Peres square and Magic-Square notation

L. Mančinska, arXiv:2610.06512v1, Section 2.2, p. 7, Eqs. (3)-(7).

Rows `R_1, R_2, R_3` and columns `C_1, C_2, C_3` are indexed by `Fin 3` (`0 ↦ R_1`, …). Two-qubit
space `ℂ² ⊗ ℂ²` has basis `Fin 2 × Fin 2` (first factor first).

* `msObs i j`: the observable in row `i`, column `j` of (3):
  `(Z⊗I, I⊗Z, Z⊗Z; I⊗X, X⊗I, X⊗X; Z⊗X, X⊗Z, Y⊗Y)`.
* `colParity j = κ_j` (4): `κ_1 = κ_2 = +1`, `κ_3 = −1`.
* `RowAns i`, `ColAns j`: valid answers, sign triples `s` with `s₁s₂s₃ = +1`, resp.
  `t₁t₂t₃ = κ_j`. Signs are `ℤˣ = {+1, −1}`.
* `rowProj i s = ∏_k (I + s_k M_{ik})/2` and `colProj j t = ∏_k (I + t_k M_{kj})/2`: the
  joint-eigenbasis (spectral) projections of row `i` / column `j` with eigenvalue pattern `s`, `t`.
* `rowTriple`, `oddTriple`: the four sign triples of product `+1`, resp. `−1`, in a fixed order;
  `colTriple j` lists the valid answers of `C_j`.
* `rStr y`, `cStr x` (5): `r_0 = c_0 = (+1, +1, +1)`, `r_1 = c_1 = (+1, −1, −1)`.
* `rvec y`, `cvec x` (6): `|r_0⟩ = |00⟩`, `|r_1⟩ = |01⟩`, `|c_0⟩ = |0+⟩`, `|c_1⟩ = |0−⟩`.
* `sxy x y = (−1)^{xy}` and `signC s ∈ ℂ` (the sign as a complex number).
-/

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The two-qubit basis index. -/
abbrev Q2 := Fin 2 × Fin 2

/-- The Mermin-Peres square (3). -/
def msObs (i j : Fin 3) : Matrix Q2 Q2 ℂ :=
  let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
  (![![pauliZ ⊗ₖ I2, I2 ⊗ₖ pauliZ, pauliZ ⊗ₖ pauliZ],
     ![I2 ⊗ₖ pauliX, pauliX ⊗ₖ I2, pauliX ⊗ₖ pauliX],
     ![pauliZ ⊗ₖ pauliX, pauliX ⊗ₖ pauliZ, pauliY ⊗ₖ pauliY]] : Fin 3 → Fin 3 → Matrix Q2 Q2 ℂ) i j

/-- Column parities `κ_j` (4). -/
def colParity (j : Fin 3) : ℤˣ := if j = 2 then -1 else 1

/-- A sign `±1` as a complex number. -/
def signC (s : ℤˣ) : ℂ := ((s : ℤ) : ℂ)

/-- `s_{xy} = (−1)^{xy}`. -/
def sxy (x y : Fin 2) : ℤˣ := if x = 1 ∧ y = 1 then -1 else 1

/-- Valid answers to the row question `R_i`: `s₁s₂s₃ = +1`. -/
abbrev RowAns (_i : Fin 3) := {s : Fin 3 → ℤˣ // s 0 * s 1 * s 2 = 1}

/-- Valid answers to the column question `C_j`: `t₁t₂t₃ = κ_j`. -/
abbrev ColAns (j : Fin 3) := {t : Fin 3 → ℤˣ // t 0 * t 1 * t 2 = colParity j}

/-- The joint spectral projection of row `i` for the sign pattern `s`. -/
noncomputable def rowProj (i : Fin 3) (s : Fin 3 → ℤˣ) : Matrix Q2 Q2 ℂ :=
  ((1 / 2 : ℂ) • (1 + signC (s 0) • msObs i 0)) * ((1 / 2 : ℂ) • (1 + signC (s 1) • msObs i 1)) *
    ((1 / 2 : ℂ) • (1 + signC (s 2) • msObs i 2))

/-- The joint spectral projection of column `j` for the sign pattern `t`. -/
noncomputable def colProj (j : Fin 3) (t : Fin 3 → ℤˣ) : Matrix Q2 Q2 ℂ :=
  ((1 / 2 : ℂ) • (1 + signC (t 0) • msObs 0 j)) * ((1 / 2 : ℂ) • (1 + signC (t 1) • msObs 1 j)) *
    ((1 / 2 : ℂ) • (1 + signC (t 2) • msObs 2 j))

/-- The four sign triples with product `+1`: `(+++), (+−−), (−+−), (−−+)`. -/
def rowTriple : Fin 4 → Fin 3 → ℤˣ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The four sign triples with product `−1`: `(−−−), (−++), (+−+), (++−)`. -/
def oddTriple : Fin 4 → Fin 3 → ℤˣ :=
  ![![-1, -1, -1], ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1]]

/-- The valid answers of the column question `C_j`, in a fixed order. -/
def colTriple (j : Fin 3) : Fin 4 → Fin 3 → ℤˣ :=
  if j = 2 then oddTriple else rowTriple

/-- The distinguished `R_1` answers `r_0 = (+1,+1,+1)`, `r_1 = (+1,−1,−1)` (5). -/
def rStr (y : Fin 2) : Fin 3 → ℤˣ := rowTriple (y.castSucc.castSucc)

/-- The distinguished `C_1` answers `c_0 = (+1,+1,+1)`, `c_1 = (+1,−1,−1)` (5). -/
def cStr (x : Fin 2) : Fin 3 → ℤˣ := rowTriple (x.castSucc.castSucc)

/-- `|r_0⟩ = |00⟩`, `|r_1⟩ = |01⟩` (6). -/
def rvec (y : Fin 2) : Q2 → ℂ := fun u => if u = (0, y) then 1 else 0

/-- `|c_0⟩ = |0+⟩`, `|c_1⟩ = |0−⟩` (6). -/
noncomputable def cvec (x : Fin 2) : Q2 → ℂ := fun u =>
  if u.1 = 0 then (if u.2 = 0 then 1 else signC (if x = 0 then 1 else -1)) / (Real.sqrt 2 : ℂ)
  else 0

end RightEntanglement


