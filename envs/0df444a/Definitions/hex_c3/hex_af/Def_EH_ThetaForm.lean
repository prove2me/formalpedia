-- Prove2me | Definitions.hex_c3.hex_af.Def_EH_ThetaForm
-- name    : EH_ThetaForm
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T11:11:00.494346+00:00
-- url     : https://prove2.me/theorems/c3af24a9-40e7-512a-a564-61b6134b5981
-- title:
--   ϑ(x; q, a), its error E_ϑ(x; q), and EH(θ) in the ϑ form
-- statement:
--   Defines, for real $x$, $q \ge 1$ and a residue $a \bmod q$:
--
--   * $\vartheta(x; q, a) = \sum_{p \le x,\ p \equiv a \ (q)} \log p$ (`thetaMod`), the sum over primes;
--   * $E_\vartheta(x; q) = \max_{(a, q) = 1} \big|\vartheta(x; q, a) - \vartheta(x)/\varphi(q)\big|$ (`ETheta`);
--   * $EH_\vartheta(\theta)$ (`EHLevelTheta`): for every $A > 0$ there is $C > 0$ with $\sum_{1 \le q \le x^\theta} E_\vartheta(x; q) \le C x / (\log x)^A$ for all $x > 2$;
--   * the proper prime powers $n \le X$ with $n \equiv a \bmod q$ (`properPowers`), and the integer $k$-th root $\max\{y : y^k \le X\}$ (`kroot`), used to compare $\vartheta$ with $\psi$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- `ϑ(x; q, a) = ∑_{p ≤ x, p ≡ a (mod q)} log p`. -/
noncomputable def thetaMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℝ :=
  ∑ p ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a ∧ p.Prime, Real.log p

/-- `E_ϑ(x; q) = max_{(a, q) = 1} |ϑ(x; q, a) − ϑ(x) / φ(q)|`. -/
noncomputable def ETheta (x : ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |thetaMod x q a - Chebyshev.theta x / (q.totient : ℝ)|

/-- `EH(θ)` in the `ϑ` form. -/
def EHLevelTheta (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta x q ≤ C * x / Real.log x ^ A

/-- The proper prime powers `n ≤ X` in the class `a` mod `q`. -/
def properPowers (X q : ℕ) (a : ZMod q) : Finset ℕ :=
  {n ∈ Ioc 0 X | (((n : ℕ) : ZMod q) = a ∧ ¬ n.Prime) ∧ IsPrimePow n}

/-- The largest `y` with `y^k ≤ X`. -/
def kroot (k X : ℕ) : ℕ := Nat.findGreatest (fun y ↦ y ^ k ≤ X) X

end ElliottHalberstam


