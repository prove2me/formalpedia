-- Prove2me | Definitions.hex_2d.hex_5b.Def_DenserPlanarSC_PauliMajorana
-- name    : DenserPlanarSC_PauliMajorana
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:58.736484+00:00
-- url     : https://prove2.me/theorems/2d5b9cee-a056-57e2-9816-25500d9c1479
-- title:
--   $l$-local Pauli strings, Jordan–Wigner Majorana products, $H=\sum_j\alpha_jP_j$ and $\|\alpha\|_1$
-- statement:
--   A **Pauli string** on $n$ qubits is $\bigotimes_{q}\sigma_q$ with $\sigma_q\in\{I,X,Y,Z\}$ acting on qubit $q$; its weight is the number of non-identity factors, and it is **$l$-local** if its weight is at most $l$.
--
--   The **Jordan–Wigner Majorana operators** of the proof of Theorem 1 (p. 33) are
--   $$\gamma_{q,0}=X_qZ_{q+1}\cdots Z_{n-1},\qquad \gamma_{q,1}=Y_qZ_{q+1}\cdots Z_{n-1}\qquad(q=0,\dots,n-1),$$
--   identity on the qubits below $q$ and the $Z$-string on the qubits above $q$, as printed. A **product of up to $l$ Majorana operators** is $\gamma_{q_1,x_1}\cdots\gamma_{q_k,x_k}$ for an ordered list of $k\le l$ labels (repetitions allowed).
--
--   For coefficients $\alpha_0,\dots,\alpha_{L-1}\in\mathbb C$ and operators $P_j$, $H=\sum_j\alpha_jP_j$, and $\|\alpha\|_1=\sum_j|\alpha_j|$ is the normalization of $\mathrm{Be}[H/\|\alpha\|_1]$ (eq. (4.8)).
--
--   **Formalization Note** The published Jordan–Wigner definition `FermiCap_Gaussian_Majorana` puts the $Z$-string on the lower qubits; the paper's is on the higher qubits, so the operators are defined here as printed.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Section IV C, Theorem 1 and its proof, pp. 32-33

import Mathlib
import Definitions.hex_a2.hex_83.Def_DenserPlanarSC_QubitGates

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace DenserPlanarSC

/-!
# `l`-local Pauli strings and Jordan–Wigner Majorana products (Theorem 1)

arXiv:2605.30455v1, Section IV C, Theorem 1 and its proof, pp. 32-33.

* A Pauli string on `n` qubits is `⊗_q σ_q` with `σ_q ∈ {I, X, Y, Z}`; tensor factor `q` acts on
  qubit `q`. It is `l`-local if at most `l` factors are not the identity.
* The Jordan–Wigner Majorana operators of the proof (p. 33):
  `γ_{q,0} = X_q Z_{q+1} ⋯ Z_{n-1}` and `γ_{q,1} = Y_q Z_{q+1} ⋯ Z_{n-1}` (identity on qubits
  `< q`, the `Z`-string on the higher qubits, as printed).
* A product of up to `l` Majorana operators is `γ_{q_1,x_1} ⋯ γ_{q_k,x_k}` with `k ≤ l`
  (an ordered list; repetitions allowed).
-/

/-- The four single-qubit Pauli labels. -/
inductive Pauli
  | I | X | Y | Z
  deriving DecidableEq

/-- The matrix of a single-qubit Pauli label. -/
def Pauli.mat : Pauli → Matrix Bool Bool ℂ
  | .I => gateI
  | .X => gateX
  | .Y => gateY
  | .Z => gateZ

/-- The tensor product `⊗_q σ_q` of single-qubit matrices, factor `q` on qubit `q`. -/
def tensorProd {n : ℕ} (σ : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun s s' => ∏ q, σ q (s q) (s' q)

/-- The operator of a Pauli string `σ : Fin n → Pauli`. -/
def pauliString {n : ℕ} (σ : Fin n → Pauli) : Op n :=
  tensorProd fun q => (σ q).mat

/-- The weight (number of non-identity factors) of a Pauli string. -/
def pauliWeight {n : ℕ} (σ : Fin n → Pauli) : ℕ :=
  (Finset.univ.filter fun q => σ q ≠ Pauli.I).card

/-- `σ` is an `l`-local Pauli string: at most `l` non-identity tensor factors. -/
def IsLocalPauli {n : ℕ} (l : ℕ) (σ : Fin n → Pauli) : Prop :=
  pauliWeight σ ≤ l

/-- The Jordan–Wigner Majorana operator `γ_{q,x}` of p. 33:
`γ_{q,0} = X_q Z_{q+1} ⋯ Z_{n-1}` (`x = false`), `γ_{q,1} = Y_q Z_{q+1} ⋯ Z_{n-1}` (`x = true`). -/
def majoranaJW {n : ℕ} (q : Fin n) (x : Bool) : Op n :=
  pauliString fun r =>
    if r < q then Pauli.I else if r = q then (if x then Pauli.Y else Pauli.X) else Pauli.Z

/-- The ordered product `γ_{q_1,x_1} ⋯ γ_{q_k,x_k}` of the Majorana operators listed. -/
def majoranaProduct {n : ℕ} (L : List (Fin n × Bool)) : Op n :=
  (L.map fun qx => majoranaJW qx.1 qx.2).prod

/-- The Hamiltonian `H = Σ_j α_j P_j` of a finite family of coefficients and operators. -/
def lcHamiltonian {n L : ℕ} (α : Fin L → ℂ) (P : Fin L → Op n) : Op n :=
  ∑ j, α j • P j

/-- The coefficient one-norm `‖α‖₁ = Σ_j |α_j|` of the given decomposition (the `α` of
`Be[H/α]` in Theorem 1, eq. (4.8)). -/
def coeffOneNorm {L : ℕ} (α : Fin L → ℂ) : ℝ :=
  ∑ j, ‖α j‖

end DenserPlanarSC


