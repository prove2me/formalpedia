-- Prove2me | Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
-- name    : BDH_BarbanDavenportHalberstam
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:50:52.886003+00:00
-- url     : https://prove2.me/theorems/f9ecec7a-fe91-5955-88e2-1c035727ad14
-- title:
--   Barban–Davenport–Halberstam variance and character sums
-- statement:
--   Definitions for the Barban–Davenport–Halberstam theorem. Here $\Lambda$ is the von Mangoldt function, $\psi(x) = \sum_{n \le x} \Lambda(n)$, $\psi(x; q, a) = \sum_{n \le x,\ n \equiv a \ (q)} \Lambda(n)$ (`psiMod`), $\psi(x, \chi) = \sum_{n \le x} \chi(n)\Lambda(n)$ (`psiChar`) and $\varphi$ is Euler's totient.
--
--   - `varianceBDH x Q` is the variance $V(x, Q) = \sum_{q \le Q} \sum_{a \bmod q,\ (a, q) = 1} \big(\psi(x; q, a) - \psi(x)/\varphi(q)\big)^2$ (`varianceBDH`).
--   - `BarbanDavenportHalberstamStatement` is the statement: for every $A > 0$ there is $C > 0$ with $V(x, Q) \le C\,\big(xQ\log x + x^2/(\log x)^A\big)$ for all real $x > 2$ and natural $Q \le x$.
--   - `bdhCoeff x χ` is $c_\chi = \psi(x, \chi) - [\chi = \chi_0]\,\psi(x)$.
--   - `primSq x d` is $\sum_{\chi \bmod d \text{ primitive}} |\psi(x, \chi)|^2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical

/-- `V(x, Q) = ∑_{q ≤ Q} ∑_{(a, q) = 1} (ψ(x; q, a) − ψ(x)/φ(q))²`. -/
noncomputable def varianceBDH (x : ℝ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ∑ a ∈ range q with Nat.Coprime a q,
    (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2

/-- **The Barban–Davenport–Halberstam theorem**, as a statement: for every `A > 0` there is `C`
with `V(x, Q) ≤ C (x Q log x + x² / (log x)^A)` for all real `x > 2` and natural `Q ≤ x`. -/
def BarbanDavenportHalberstamStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ Q : ℕ, (Q : ℝ) ≤ x →
    varianceBDH x Q ≤ C * (x * Q * Real.log x + x ^ 2 / Real.log x ^ A)

/-- The coefficient `c_χ = ψ(x, χ) − [χ = χ₀] ψ(x)`. -/

noncomputable def bdhCoeff (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  psiChar x χ - if χ = 1 then (Chebyshev.psi x : ℂ) else 0

/-- The sum of `|ψ(x, χ)|²` over the primitive characters mod `d`. -/
noncomputable def primSq (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖ ^ 2

end ElliottHalberstam


