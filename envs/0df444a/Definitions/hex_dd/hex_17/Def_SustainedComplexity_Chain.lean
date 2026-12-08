-- Prove2me | Definitions.hex_dd.hex_17.Def_SustainedComplexity_Chain
-- name    : SustainedComplexity_Chain
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:09.075469+00:00
-- url     : https://prove2.me/theorems/dd17f4b1-e272-5c8c-8ada-b69adc3be356
-- title:
--   The spin chain H_n of Lemma S1, H̃_n(x), analytic eigenvalue branches and the induction hypotheses (H1)_n, (H2)_n
-- statement:
--   (SM pp. 6-7) For qubits $1,\dots,n$ and parameters $(h_j,g_j,J_j)_{j=1}^{n-1}$:
--
--   1. (Eq. (22)) $H_n=Z_1+\sum_{j=1}^{n-1}[h_jQ_j+J_j(g_j+Q_j)Z_{j+1}]$, $Q_j=X_j+Z_j$.
--   2. (Eq. (25)) $\tilde H_n(x)=H_n+xQ_n$.
--   3. $(H1)_n$: $\sum_\mu m_\mu E^{(n)}_\mu\neq0$ for every multiplicity vector $m$ of order $k$.
--   4. Real analytic branches on $(a,b)$, $a<b$: functions $\tilde E^{(n)}_\mu$ real analytic on $(a,b)$ whose values at each $x\in(a,b)$ are the energies of $\tilde H_n(x)$ with multiplicity.
--   5. $(H2)_n$: there is an open interval $I_n$ with such branches for which $\sum_\mu m_\mu\tilde E^{(n)\prime\prime}_\mu$ is not identically zero on $I_n$ for every multiplicity vector $m$.
--
--   **Formalization Note** Qubit $j$ is index $j-1$; the parameters are three sequences and $H_n$ reads only indices $0,\dots,n-2$, so $H_{n+1}$ is obtained by setting $h_n,g_n,J_n$ at index $n-1$ (Eq. (27)).
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S1, Eq. (22), SM p. 6 (PDF 15); Eq. (25) and the induction hypotheses, SM p. 7 (PDF 16)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace SustainedComplexity

open Classical

/-!
# The spin chain `H_n` of Lemma S1 and the induction hypotheses `(H1)_n`, `(H2)_n`

arXiv:2609.26885v2, Lemma S1, Eq. (22) (SM p. 6, PDF 15); Eq. (25) and the induction hypotheses
(SM p. 7, PDF 16).

The chain has qubits `1, …, n` of the paper at indices `0, …, n − 1`. The parameters
`(h_j, g_j, J_j)`, `j = 1, …, n − 1`, are the values `h (j − 1)`, `g (j − 1)`, `J (j − 1)` of three
sequences; `H_n` only reads the indices `0, …, n − 2`, so `H_{n+1}` is `H_n` with the new parameters
`h_n = h (n − 1)`, `g_n = g (n − 1)`, `J_n = J (n − 1)` (Eq. (27)).
-/

/-- The single-qubit operator `M` acting on qubit `i` of a chain of `n` qubits (`M_i ⊗ I`). -/
def siteOp {n : ℕ} (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) : Op (Fin n) :=
  fun x y => M (x i) (y i) * (if ∀ j, j ≠ i → x j = y j then 1 else 0)

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `Q_j = X_j + Z_j`. -/
def Qop {n : ℕ} (i : Fin n) : Op (Fin n) := siteOp i pauliX + siteOp i pauliZ

/-- The chain Hamiltonian (Eq. (22)):
`H_n = Z_1 + ∑_{j=1}^{n−1} [h_j Q_j + J_j (g_j + Q_j) Z_{j+1}]` (for `n = 0`, the zero operator). -/
def chainHam (n : ℕ) (h g J : ℕ → ℝ) : Op (Fin n) :=
  (if h0 : 0 < n then siteOp ⟨0, h0⟩ pauliZ else 0) +
    ∑ j : Fin n, if hj : j.val + 1 < n then
      (h j : ℂ) • Qop j + (J j : ℂ) • (((g j : ℂ) • (1 : Op (Fin n)) + Qop j) *
        siteOp ⟨j.val + 1, hj⟩ pauliZ)
    else 0

/-- `H̃_n(x) = H_n + x Q_n` (Eq. (25)), `Q_n` on the last qubit. -/
def tildeHam (n : ℕ) (h g J : ℕ → ℝ) (x : ℝ) : Op (Fin n) :=
  chainHam n h g J + (if hn : 0 < n then (x : ℂ) • Qop ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else 0)

/-- `(H1)_n`: `∑_μ m_μ E^{(n)}_μ ≠ 0` for every multiplicity vector `m` of order `k`, where
`E^{(n)}` lists the energies of `H_n` (any orthonormal eigenbasis; the condition does not depend
on the listing). -/
def HypH1 (n k : ℕ) (h g J : ℕ → ℝ) : Prop :=
  ∀ (u : Config (Fin n) → Config (Fin n) → ℂ) (E : Config (Fin n) → ℝ),
    IsONEigenbasis (chainHam n h g J) u E →
      ∀ m, IsMultiplicityVector k m → ∑ μ, (m μ : ℝ) * E μ ≠ 0

/-- `f` lists real analytic eigenvalue branches `Ẽ^{(n)}_μ(x)` of `H̃_n(x)` on the nonempty open
interval `(a, b)`: each `f μ` is real analytic there, and for every `x ∈ (a, b)` the values
`f μ x` are the energies of `H̃_n(x)` with multiplicity (for an orthonormal eigenbasis). -/
def IsAnalyticBranches (n : ℕ) (h g J : ℕ → ℝ) (a b : ℝ)
    (f : Config (Fin n) → ℝ → ℝ) : Prop :=
  a < b ∧ (∀ μ, AnalyticOnNhd ℝ (f μ) (Set.Ioo a b)) ∧
    ∀ x ∈ Set.Ioo a b, ∃ u, IsONEigenbasis (tildeHam n h g J x) u (fun μ => f μ x)

/-- `(H2)_n`: there is an open interval `I_n` on which the energies `Ẽ^{(n)}_μ(x)` of `H̃_n(x)` are
real analytic and, for every multiplicity vector `m` of order `k`, `∑_μ m_μ Ẽ^{(n)}_μ''(x)` is not
identically zero on `I_n`. -/
def HypH2 (n k : ℕ) (h g J : ℕ → ℝ) : Prop :=
  ∃ (a b : ℝ) (f : Config (Fin n) → ℝ → ℝ), IsAnalyticBranches n h g J a b f ∧
    ∀ m, IsMultiplicityVector k m →
      ¬ ∀ x ∈ Set.Ioo a b, ∑ μ, (m μ : ℝ) * deriv (deriv (f μ)) x = 0

end SustainedComplexity


