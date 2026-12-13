-- Prove2me | Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
-- name    : EH_LargeModuli
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T11:48:33.159002+00:00
-- url     : https://prove2.me/theorems/d7b6fd4b-29fb-506e-b250-64024e6fff51
-- title:
--   Sums over primitive characters and the large-moduli bound
-- statement:
--   Defines $P_N(d) = \mathop{{\sum}^{*}}\limits_{\chi \bmod d}\big|\sum_{n \le N}\Lambda(n)\chi(n)\big|$, the sum over primitive characters modulo $d$ (`primSum`), and the explicit bound
--   $$4D\,\psi(V) + 8D^2U\big(\log N + \psi(V)\big) + \big(\lfloor\log_2 N\rfloor + 1\big)\big(2 + \log(N+1)\big)\log N\Big(\frac{14N}{Q_1} + \frac{18N}{\sqrt V} + \frac{16N}{\sqrt U} + 20D\sqrt N\Big)$$
--   (`moduliBlockBound`) for one dyadic block of moduli, where $\psi(V) = \sum_{e \le V}\Lambda(e)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeModuli.lean

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical in
/-- `P_N(d) = ∑*_{χ mod d} |∑_{n ≤ N} Λ(n) χ(n)|`, the sum over the primitive characters mod `d`. -/
noncomputable def primSum (N d : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod d)‖

/-- The bound for one dyadic block of moduli. -/
noncomputable def moduliBlockBound (D Q₁ U V N : ℕ) : ℝ :=
  4 * D * ∑ e ∈ Ioc 0 V, Λ e + 8 * (D : ℝ) ^ 2 * (U * (Real.log N + ∑ e ∈ Ioc 0 V, Λ e)) +
    (Nat.log 2 N + 1 : ℕ) * ((2 + Real.log ((N : ℝ) + 1)) * (Real.log N *
      (14 * N / Q₁ + 18 * N / √(V : ℝ) + 16 * N / √(U : ℝ) + 20 * D * √(N : ℝ))))

end ElliottHalberstam


