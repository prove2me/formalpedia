-- Prove2me | Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers
-- name    : GaussFlowTest_Testers
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:49.472593+00:00
-- url     : https://prove2.me/theorems/fec35d4c-8fc6-52cf-a05f-d17f846a3e69
-- title:
--   Threshold rule on independent blocks and $(a,b)$ tolerant testers on $N$ copies for inputs in a sector
-- statement:
--   - `thresholdAccept M τ r` $=\Pr[\bar Y<\tau]=\sum_{k:\,k/M<\tau}\binom Mk r^k(1-r)^{M-k}$, the acceptance probability of the threshold rule on $M$ independent blocks each rejecting with probability $r$ (C.5).
--   - `IsCopyTesterOn S T N E a b δ`: $0\le E\le I$ on $H^{\otimes N}$ and every unit input $\psi\in S$ is accepted with probability $\ge1-\delta$ if $d_T(\psi)\le a$ and $\le\delta$ if $d_T(\psi)\ge b$.
--
--   **Formalization Note** For $S$ the whole space `IsCopyTesterOn` is the published `GaussTesting.Supplement.IsCopyTester`; the restricted input set is needed for the fixed-parity family $G_F^\sigma$ (Theorem D.15).
-- source:
--   arXiv:2609.40270v1, Section C 2 (Eq. (C.5), Proposition C.1), pp. 14-15; Theorem D.15, p. 42

import Definitions.hex_22.hex_f4.Def_GaussTesting_Supplement_IsCopyTester

/-!
# Repeated block tests and testers

Yaghubi Rad, Puig, Hassanandani, Coffman, Eisert, Bravo-Prieto, Mele, arXiv:2609.40270v1,
Section C 2 (Eq. (C.5) and Proposition C.1, pp. 14-15), Theorem D.15 (p. 42).

**Formalization Note.**
* `M` independent blocks reject with probability `r` each; `k` rejecting blocks occur with probability
  `C(M,k) r^k (1 − r)^{M−k}`, and the threshold rule accepts iff `Ȳ = k/M < τ`.
* A tester on `N` copies is an effect `0 ≤ E ≤ I` on `H^{⊗N}` (arbitrary joint, adaptive and randomized
  measurements, by Naimark dilation), accepting `ψ` with probability `⟨ψ^{⊗N}, E ψ^{⊗N}⟩`
  (published `GaussTesting.Supplement.copyAccept`). `IsCopyTesterOn S` requires the two error bounds
  only for unit inputs in `S` (a parity sector for the fixed-parity family); for `S = univ` it is the
  published `GaussTesting.Supplement.IsCopyTester`.
-/

namespace GaussFlowTest

open GaussTesting GaussTesting.Supplement

/-- The probability that the threshold rule accepts: `Pr[Ȳ < τ]`, `Ȳ` the fraction of the `M`
independent blocks that reject, each with probability `r` (C.5). -/
noncomputable def thresholdAccept (M : ℕ) (τ r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1),
    if (k : ℝ) / M < τ then (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) else 0

/-- An `(a, b)` tolerant tester on `N` copies with each error at most `δ`, for the unit inputs in
`S`: an effect `E` with `Pr[accept] ≥ 1 − δ` when `d_T(ψ) ≤ a` and `Pr[accept] ≤ δ` when
`d_T(ψ) ≥ b`. -/
def IsCopyTesterOn {ι : Type*} (S : Set (Ell2 ι)) (T : Set (Ell2 ι)) (N : ℕ)
    (E : Ell2 (Fin N → ι) →L[ℂ] Ell2 (Fin N → ι)) (a b δ : ℝ) : Prop :=
  E.IsPositive ∧ (1 - E).IsPositive ∧
    ∀ ψ : Ell2 ι, ‖ψ‖ = 1 → ψ ∈ S →
      (distTo ψ T ≤ a → 1 - δ ≤ copyAccept E ψ) ∧ (b ≤ distTo ψ T → copyAccept E ψ ≤ δ)

end GaussFlowTest


