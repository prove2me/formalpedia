-- Prove2me | Definitions.hex_bb.hex_cc.Def_HoltzRH
-- name    : HoltzRH
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-04T13:00:11.042008+00:00
-- url     : https://prove2.me/theorems/bbcc3152-b8ea-5466-bcbf-8a148f0838d0
-- title:
--   Holtz: admissible primes, $R_d$, and the fourth-power hypothesis (H)
-- statement:
--   Notation for O. Holtz, *The Riemann Hypothesis for humans* (arXiv:2612.03144), §1.
--
--   Let $Q = 18480$. A natural number $d$ is **admissible** if $d$ is prime and $d \equiv 9239 \pmod{Q}$.
--
--   For a prime $d$ and $y > 0$, let $\chi_d(a) = \left(\frac{a}{d}\right)$ be the Legendre symbol and define the remainder
--   $$R_d(y) = \sum_{\substack{a \le y \\ a \equiv 1 \ (\mathrm{mod}\ Q)}} \Lambda(a)\,\bigl(1-\chi_d(a)\bigr)\Bigl(\frac1a - \frac1y\Bigr) - \frac{\log y}{\varphi(Q)} - c_d,$$
--   where $\Lambda$ is von Mangoldt's function. The constant $c_d$ is the one that makes $R_d$ the paper's remainder: $c_d = \operatorname{Re} \mathcal{D}(1)$, with
--   $$\mathcal{D}(s) = \frac{1}{\varphi(Q)}\Bigl(\sum_{\xi \bmod Q}\Bigl(\frac{\tilde L'}{\tilde L}(s,\xi\chi_d) - \frac{\tilde L'}{\tilde L}(s,\xi)\Bigr) - 1\Bigr),$$
--   where $\tilde L(s,\xi)$ is the Dirichlet $L$-function, or $(s-1)L(s,\xi)$ when $\xi$ is principal. In Lean, $R_d$ is the platform's `GRHLean.primeError d Q`.
--
--   The **fourth-power sum** is $S_d(T) = \sum_{j=1}^{\lfloor T \rfloor} 4 j^3 R_d(j^4)$.
--
--   The **fourth-power hypothesis (H)** says: for every $\varepsilon > 0$ and every prime $d \equiv 9239 \pmod Q$ there is a constant $C$ such that
--   $$S_d(T) \le C\, T^{2+\varepsilon} \quad \text{for all } T \ge 2.$$
-- source:
--   O. Holtz, The Riemann Hypothesis for humans, arXiv:2612.03144, §1 (definition of Q, admissible d, R_d and hypothesis (H)); https://arxiv.org/abs/2612.03144

import Definitions.hex_22.hex_43.Def_GRHLeanT001

/-! Definitions for O. Holtz, "The Riemann Hypothesis for humans", arXiv:2612.03144, §1–§2. -/

namespace HoltzRH

open Finset

/-- The modulus `Q = 18480 = 2⁴·3·5·7·11` of the paper. -/
abbrev Q : ℕ := 18480

/-- A natural number `d` is *admissible* if it is a prime with `d ≡ 9239 (mod Q)`. -/
def IsAdmissible (d : ℕ) : Prop := d.Prime ∧ d % Q = 9239

/-- The weighted prime remainder `R_d(y)` of (1): the sum of `Λ(a)(1 - (a/d))(1/a - 1/y)` over
`a ≤ y`, `a ≡ 1 (mod Q)`, minus `log y / φ(Q)` and the constant `c_d`. It is the platform's
`GRHLean.primeError d Q y`. -/
noncomputable def R (d : Nat.Primes) (y : ℝ) : ℝ := GRHLean.primeError d Q y

/-- The fourth-power sampled sum `∑_{1 ≤ j ≤ T} 4 j³ R_d(j⁴)`. -/
noncomputable def fourthPowerSum (d : Nat.Primes) (T : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 ⌊T⌋₊, 4 * (j : ℝ) ^ 3 * R d ((j : ℝ) ^ 4)

/-- Hypothesis (H) of Theorem 1.1: for every `ε > 0` and every admissible prime `d` there is a
constant `C` with `∑_{j ≤ T} 4 j³ R_d(j⁴) ≤ C T^{2+ε}` for all `T ≥ 2`. -/
def FourthPowerHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ d : Nat.Primes, (d : ℕ) % Q = 9239 →
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → fourthPowerSum d T ≤ C * T ^ (2 + ε)

end HoltzRH


