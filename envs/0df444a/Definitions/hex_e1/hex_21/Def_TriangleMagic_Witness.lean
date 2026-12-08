-- Prove2me | Definitions.hex_e1.hex_21.Def_TriangleMagic_Witness
-- name    : TriangleMagic_Witness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:29:36.853183+00:00
-- url     : https://prove2.me/theorems/e1210ffe-5d7f-5cb4-a4f8-50ee85e5af84
-- title:
--   Magic witnesses, linear detection with $M$ observables, the minimal magic purity $r_n$ and Conjecture 1
-- statement:
--   A **magic witness** on $n$ qubits is a Hermitian $W$ with $\mathrm{Tr}(W\sigma)\ge0$ for every stabilizer state $\sigma\in\mathrm{STAB}_n$ (E1); it detects $\rho$ when $\mathrm{Tr}(W\rho)<0$.
--
--   A **linear detection method** with observables $O_1,\dots,O_M$ detects the magic of $\rho$ when no stabilizer state has the same expectation values: for every $\sigma\in\mathrm{STAB}_n$ there is $i$ with $\mathrm{Tr}(O_i\sigma)\ne\mathrm{Tr}(O_i\rho)$.
--
--   The **minimal magic purity** $r_n=\inf\{\mathrm{Tr}\rho^2:\rho\text{ an }n\text{-qubit density matrix},\ \rho\notin\mathrm{STAB}_n\}$ (Theorem 9).
--
--   **Conjecture 1** at $n$ qubits ($d=2^n$): every $n$-qubit state with purity at most $1/(d-1/2)$ is a mixture of stabilizer pure states.
--
--   **Formalization Note** $r_n$ is a real `sInf`; for $n\ge1$ the set is nonempty (pure magic states exist) and bounded below by $0$, so it is the true infimum (every statement using it assumes $n\ge1$). Conjecture 1 is a definition (a hypothesis of Theorem 8), not a claim.
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Section V, p. 5; Eq. (E1), p. 14; p. 15; Theorem 9, p. 13; Conjecture 1, p. 4

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

/-!
# Magic witnesses, linear detection, the minimal magic purity `r_n` and Conjecture 1

arXiv:2512.16777v2, Section V, p. 5; Appendix E, Eq. (E1), p. 14, and p. 15; Theorem 9, p. 13;
Conjecture 1, p. 4.
-/

namespace TriangleMagic

open QThermalClassical QThermalClassical.Supplement

/-- A magic witness (Eq. (E1)): a Hermitian `W` with `Tr(Wσ) ≥ 0` for every stabilizer state
`σ ∈ STAB_n`. It detects `ρ` when `Tr(Wρ) < 0`. -/
def IsMagicWitness {n : ℕ} (W : Mat n) : Prop :=
  W.IsHermitian ∧ ∀ σ ∈ (STAB : Set (Mat n)), 0 ≤ ovl W σ

/-- A linear detection method with observables `O₁, …, O_M` detects the magic of `ρ` (p. 5,
p. 15) when no stabilizer state has the same expectation values: for every `σ ∈ STAB_n` some
`Tr(Oᵢσ) ≠ Tr(Oᵢρ)`. -/
def LinearDetects {n M : ℕ} (O : Fin M → Mat n) (ρ : Mat n) : Prop :=
  ∀ σ ∈ (STAB : Set (Mat n)), ∃ i, ovl (O i) σ ≠ ovl (O i) ρ

/-- The infimum `r_n` of the purities `Tr ρ²` of `n`-qubit magic states (density matrices
outside `STAB_n`) (Theorem 9, p. 13). For `n ≥ 1` the set is nonempty (pure magic states
exist) and bounded below by `0`. -/
noncomputable def minMagicPurity (n : ℕ) : ℝ :=
  sInf {p : ℝ | ∃ ρ : Mat n, IsDensity ρ ∧ ρ ∉ (STAB : Set (Mat n)) ∧ p = purity ρ}

/-- Conjecture 1 (p. 4) at `n` qubits (`d = 2ⁿ`): every `n`-qubit state with purity at most
`1/(d − 1/2)` is a mixture of stabilizer pure states. -/
def Conjecture1 (n : ℕ) : Prop :=
  ∀ ρ : Mat n, IsDensity ρ → purity ρ ≤ 1 / ((2 : ℝ) ^ n - 1 / 2) → ρ ∈ (STAB : Set (Mat n))

end TriangleMagic


