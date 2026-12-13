-- Prove2me | Definitions.hex_cf.hex_7f.Def_EH_Basic
-- name    : EH_Basic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T11:08:33.225543+00:00
-- url     : https://prove2.me/theorems/cf7f2d8d-3331-5ea4-8a3a-c83b6676dbd7
-- title:
--   Elliott–Halberstam: π(x; q, a), E(x; q), EH(θ), the Bombieri–Vinogradov statements
-- statement:
--   Defines $\pi(x;q,a)$, the error $E(x;q) = \max_{(a,q)=1} |\pi(x;q,a) - \pi(x)/\varphi(q)|$, the level statement $EH(\theta)$: $\sum_{1\le q\le x^\theta} E(x;q) \le C_A x/(\log x)^A$, the Elliott–Halberstam conjecture (for all $\theta<1$), the Bombieri–Vinogradov statement (for all $\theta<1/2$), and the same objects with $\psi(x;q,a) = \sum_{n\le x,\, n\equiv a} \Lambda(n)$ in place of $\pi$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Basic.lean

import Mathlib

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- `π(x; q, a)`: the number of primes `p ≤ x` with `p ≡ a (mod q)`. -/
def primeCountingMod (x q : ℕ) (a : ZMod q) : ℕ :=
  #{p ∈ Nat.primesLE x | ((p : ℕ) : ZMod q) = a}

/-- `E(x; q) = max_{(a, q) = 1} |π(x; q, a) − π(x) / φ(q)|`. -/
noncomputable def E (x q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |(primeCountingMod x q a : ℝ) - (Nat.primeCounting x : ℝ) / (q.totient : ℝ)|

/-- `EH(θ)`: for every `A > 0` there is `C > 0` with `∑_{1 ≤ q ≤ x^θ} E(x; q) ≤ C x / (log x)^A`
for all integers `x > 2`. -/
def EHLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A

/-- **The Elliott–Halberstam conjecture** (open): `EH(θ)` holds for every `θ < 1`. -/
def ElliottHalberstamConjecture : Prop :=
  ∀ θ : ℝ, θ < 1 → EHLevel θ

/-- **The Bombieri–Vinogradov theorem**, as a statement: `EH(θ)` holds for every `θ < 1/2`.
This is a theorem (Bombieri, A. I. Vinogradov, 1965) and it is proved in `SiegelTheorem.lean`
(`bombieriVinogradov`). -/
def BombieriVinogradovStatement : Prop :=
  ∀ θ : ℝ, θ < 1 / 2 → EHLevel θ

/-- `ψ(x; q, a) = ∑_{n ≤ x, n ≡ a (mod q)} Λ(n)`. -/
noncomputable def psiMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℝ :=
  ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a, Λ n

/-- `E_ψ(x; q) = max_{(a, q) = 1} |ψ(x; q, a) − ψ(x) / φ(q)|`. -/
noncomputable def EPsi (x : ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|

/-- `EH(θ)` in the `ψ` form: for every `A > 0` there is `C > 0` with
`∑_{1 ≤ q ≤ x^θ} E_ψ(x; q) ≤ C x / (log x)^A` for all real `x > 2`. -/
def EHLevelPsi (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q ≤ C * x / Real.log x ^ A

/-- The Elliott–Halberstam conjecture in the `ψ` form (open). -/
def ElliottHalberstamConjecturePsi : Prop :=
  ∀ θ : ℝ, θ < 1 → EHLevelPsi θ

/-- The Bombieri–Vinogradov theorem in the `ψ` form, as a statement (proved in
`SiegelTheorem.lean`, `bombieriVinogradovPsi`). -/
def BombieriVinogradovStatementPsi : Prop :=
  ∀ θ : ℝ, θ < 1 / 2 → EHLevelPsi θ

end ElliottHalberstam


