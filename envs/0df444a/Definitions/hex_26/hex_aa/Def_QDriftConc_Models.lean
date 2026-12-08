-- Prove2me | Definitions.hex_26.hex_aa.Def_QDriftConc_Models
-- name    : QDriftConc_Models
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:46.260974+00:00
-- url     : https://prove2.me/theorems/26aacf41-b729-5f88-bb04-3348075ee9ec
-- title:
--   Pauli-$Z$ Hamiltonians on $n$ qubits: $Z_k$, $Z_p$, and the term lists of Eqs. (15), (D1), (D3)
-- statement:
--   The $n$-qubit space is $\mathbb C^{2^n}$; the computational basis vector $|b_1\dots b_n\rangle$ is the index $i$ whose binary digit $k$ is $b_k$.
--
--   * $Z_k=I\otimes\cdots\otimes Z\otimes\cdots\otimes I$ ($Z$ on qubit $k$) is diagonal with entries $(-1)^{b_k}$.
--   * $Z_p=Z^{p_1}\otimes\cdots\otimes Z^{p_n}$ ($p\in\{0,1\}^n$, $Z^0=I$, $Z^1=Z$) is diagonal with entries $(-1)^{\langle b,p\rangle}$ (Eq. (D4)).
--   * Term lists: (15) $h_k=\frac1nZ_k$, so $H=\frac1n\sum_kZ_k$; (D1) $h_k=Z_k$, $H=\sum_kZ_k$; (D3) $h_p=Z_p$, $H=\sum_pZ_p$.
--
--   **Formalization Note** The tensor-product operators are written directly as the diagonal matrices they are; qubit $k$ is binary digit $k$ of the index (any fixed ordering gives unitarily equivalent operators).
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, p. 8 (Eq. (15)), p. 25 (Eq. (D1)), p. 26 (Eqs. (D3)–(D4))

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder

noncomputable section

namespace QDriftConc

/-!
# Pauli-Z Hamiltonians on `n` qubits: Eqs. (15), (D1), (D3)

Chen, Huang, Kueng, Tropp, *Concentration for random product formulas*, arXiv:2008.11751v4,
p. 8 (Eq. (15)), p. 25 (Eq. (D1)), p. 26 (Eqs. (D3)–(D4)).

The `n`-qubit space `(ℂ²)^{⊗n}` is `ℂ^{2^n}`; the computational basis vector `|b_1 … b_n⟩` is
the index `i : Fin (2^n)` whose binary digit `k` (`Nat.testBit i k`) is the bit of qubit `k`
(`k = 0, …, n − 1` for the paper's `1, …, n`). Every operator here is diagonal in this basis:
`Z_k = I ⊗ ⋯ ⊗ Z ⊗ ⋯ ⊗ I` (`Z` on qubit `k`) has diagonal entry `(−1)^{b_k}`, and
`Z_p = Z^{p_1} ⊗ ⋯ ⊗ Z^{p_n}` (`Z^0 = I`, `Z^1 = Z`, `p ∈ {0,1}^n`) has diagonal entry
`(−1)^{⟨b, p⟩}` (Eq. (D4)).
-/

open QDriftCompiler

/-- `Z_k`, the Pauli `Z` on qubit `k` and the identity elsewhere (Eqs. (15), (D1)). -/
def pauliZOn (n : ℕ) (k : Fin n) : Op (2 ^ n) :=
  Matrix.diagonal fun i => if Nat.testBit i.1 k.1 then -1 else 1

/-- `Z_p = Z^{p_1} ⊗ ⋯ ⊗ Z^{p_n}` for `p ∈ {0,1}^n` (Eq. (D3)); `Z_0 = I`. -/
def pauliZString (n : ℕ) (p : Fin n → Fin 2) : Op (2 ^ n) :=
  Matrix.diagonal fun i =>
    (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n => p k = 1 ∧ Nat.testBit i.1 k.1).card

/-- The terms `h_k = (1/n) Z_k` of the Hamiltonian (15), `H = (1/n) Σ_{k=1}^n Z_k`. -/
def terms15 (n : ℕ) : Fin n → Op (2 ^ n) := fun k => ((1 / n : ℝ) : ℂ) • pauliZOn n k

/-- The terms `h_k = Z_k` of the Hamiltonian (D1), `H = Σ_{k=1}^n Z_k`. -/
def termsD1 (n : ℕ) : Fin n → Op (2 ^ n) := fun k => pauliZOn n k

/-- The terms `h_p = Z_p`, `p ∈ {0,1}^n`, of the Hamiltonian (D3), `H = Σ_p Z_p`. -/
def termsD3 (n : ℕ) : (Fin n → Fin 2) → Op (2 ^ n) := fun p => pauliZString n p

end QDriftConc


