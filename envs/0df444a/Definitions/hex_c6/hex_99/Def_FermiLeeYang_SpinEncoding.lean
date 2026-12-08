-- Prove2me | Definitions.hex_c6.hex_99.Def_FermiLeeYang_SpinEncoding
-- name    : FermiLeeYang_SpinEncoding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:54.886479+00:00
-- url     : https://prove2.me/theorems/c699f202-3896-5b2e-b069-95321c4734ef
-- title:
--   Two-mode qubit encoding (17), encoded projector, spin Lee-Yang class (15)-(16) on qubits and on the Fock space
-- statement:
--   Qubit $i$ of $n$ is encoded in the modes $(i,\uparrow),(i,\downarrow)$: $Z_i=n_{i\uparrow}+n_{i\downarrow}-I$, $X_i=a^\dagger_{i\uparrow}a^\dagger_{i\downarrow}+a_{i\downarrow}a_{i\uparrow}$, $Y_i=-i(a^\dagger_{i\uparrow}a^\dagger_{i\downarrow}-a_{i\downarrow}a_{i\uparrow})$ (Eq. (17)). The encoded subspace (every site empty or doubly occupied) has projector $P_{\rm enc}=\prod_i(n_{i\uparrow}n_{i\downarrow}+(I-n_{i\uparrow})(I-n_{i\downarrow}))$. Spin coefficients $w^z,w^x,w^y,w^{xy},w^{yx}$ are real, $w_{ij}=\begin{pmatrix}w^x_{ij}&w^{xy}_{ij}\\w^{yx}_{ij}&w^y_{ij}\end{pmatrix}$, and condition (16) is $w^z_{ij}\ge\|w_{ij}\|_{\rm op}$ for all $i<j$ (operator norm on Euclidean $\mathbb R^2$, the published `ImpuritySim.specNorm`). $H_s=\sum_{i<j}(-w^z_{ij}Z_iZ_j+w^x_{ij}X_iX_j+w^y_{ij}Y_iY_j+w^{xy}_{ij}X_iY_j+w^{yx}_{ij}Y_iX_j)$ (Eq. (15)) is defined for any families $Z,X,Y$: on $n$ qubits with the standard Pauli matrices ($Z|0\rangle=|0\rangle$, from the published `FermiCap.Gaussian` Paulis) and on the Fock space with (17). $\sum_iZ_i$ is the longitudinal field.
--
--   **Formalization Note** The paper's explicit formula for $\|w_{ij}\|_{\rm op}$ (p. 6) is the operator norm used here.
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.3, Eqs. (15)-(17), pp. 6-7

import Definitions.hex_6a.hex_34.Def_FermiLeeYang_LYHam
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_92.hex_3c.Def_ImpuritySim_Fermion

set_option autoImplicit false

noncomputable section

open Matrix

namespace FermiLeeYang

variable {n N : ℕ}

/-- The encoded Pauli `Z_i = n_{i↑} + n_{i↓} − I` of Eq. (17) (qubit `i` ↔ modes `(i, ↑) = (i, 0)`,
`(i, ↓) = (i, 1)`) (arXiv:2609.23942v2, Eq. (17), p. 6). -/
def encZ (e : Fin n × Fin 2 ≃ Fin N) (i : Fin n) : Op N :=
  numAt e (i, 0) + numAt e (i, 1) - 1

/-- The encoded Pauli `X_i = a†_{i↑}a†_{i↓} + a_{i↓}a_{i↑}` of Eq. (17). -/
def encX (e : Fin n × Fin 2 ≃ Fin N) (i : Fin n) : Op N :=
  creAt e (i, 0) * creAt e (i, 1) + annAt e (i, 1) * annAt e (i, 0)

/-- The encoded Pauli `Y_i = −i(a†_{i↑}a†_{i↓} − a_{i↓}a_{i↑})` of Eq. (17). -/
def encY (e : Fin n × Fin 2 ≃ Fin N) (i : Fin n) : Op N :=
  (-Complex.I) • (creAt e (i, 0) * creAt e (i, 1) - annAt e (i, 1) * annAt e (i, 0))

/-- The projector onto the encoded subspace: every site empty or doubly occupied,
`P_enc = Π_i (n_{i↑} n_{i↓} + (I − n_{i↑})(I − n_{i↓}))` (arXiv:2609.23942v2, Section 1.3, p. 6). -/
def encProj (e : Fin n × Fin 2 ≃ Fin N) : Op N :=
  ((List.finRange n).map fun i =>
    numAt e (i, 0) * numAt e (i, 1) + (1 - numAt e (i, 0)) * (1 - numAt e (i, 1))).prod

/-- The coefficients of a two-body spin Hamiltonian (15): `w^z, w^x, w^y, w^{xy}, w^{yx}`, real, indexed
by ordered pairs of qubits (only `i < j` is used) (arXiv:2609.23942v2, Eq. (15), p. 6). -/
structure SpinCoeffs (n : ℕ) where
  wz : Fin n → Fin n → ℝ
  wx : Fin n → Fin n → ℝ
  wy : Fin n → Fin n → ℝ
  wxy : Fin n → Fin n → ℝ
  wyx : Fin n → Fin n → ℝ

/-- The `2 × 2` real matrix `w_ij = [[w^x_ij, w^{xy}_ij], [w^{yx}_ij, w^y_ij]]` of Eq. (16). -/
def SpinCoeffs.wmat (c : SpinCoeffs n) (i j : Fin n) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c.wx i j, c.wxy i j; c.wyx i j, c.wy i j]

/-- Condition (16): `w^z_ij ≥ ‖w_ij‖_op` for every pair `i < j` (operator norm on Euclidean `ℝ²`, the published `ImpuritySim.specNorm`)
(arXiv:2609.23942v2, Eq. (16), p. 6). -/
def SpinCoeffs.IsLeeYang (c : SpinCoeffs n) : Prop :=
  ∀ i j : Fin n, i < j → ImpuritySim.specNorm (c.wmat i j) ≤ c.wz i j

/-- The spin Hamiltonian (15),
`Σ_{i<j} (−w^z_ij Z_iZ_j + w^x_ij X_iX_j + w^y_ij Y_iY_j + w^{xy}_ij X_iY_j + w^{yx}_ij Y_iX_j)`,
for any families of operators `Z, X, Y` playing the Pauli operators of qubit `i`
(arXiv:2609.23942v2, Eq. (15), p. 6). -/
def spinHam {ι : Type*} [Fintype ι] [DecidableEq ι] (c : SpinCoeffs n)
    (Z X Y : Fin n → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i, ∑ j, if i < j then
      (-(c.wz i j : ℂ)) • (Z i * Z j) + (c.wx i j : ℂ) • (X i * X j) + (c.wy i j : ℂ) • (Y i * Y j) +
        (c.wxy i j : ℂ) • (X i * Y j) + (c.wyx i j : ℂ) • (Y i * X j)
    else 0

/-- The single-qubit Pauli `σ` acting on qubit `i` of `n` qubits (computational basis
`Fin n → Fin 2`, `Z|0⟩ = |0⟩`), built from the published `FermiCap.Gaussian.pauliString`. -/
def qubitPauli (σ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) : FermiCap.Gaussian.Op n :=
  FermiCap.Gaussian.pauliString (fun k => if k = i then σ else 1)

/-- The spin Hamiltonian (15) on `n` qubits, with the standard Pauli matrices. -/
def spinHamQubit (c : SpinCoeffs n) : FermiCap.Gaussian.Op n :=
  spinHam c (qubitPauli FermiCap.Gaussian.pauliZ) (qubitPauli FermiCap.Gaussian.pauliX)
    (qubitPauli FermiCap.Gaussian.pauliY)

/-- The longitudinal field `Σ_i Z_i` on `n` qubits (arXiv:2609.23942v2, Section 1.3, p. 6). -/
def qubitZField (n : ℕ) : FermiCap.Gaussian.Op n := ∑ i, qubitPauli FermiCap.Gaussian.pauliZ i

end FermiLeeYang


