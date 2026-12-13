-- Prove2me | Definitions.hex_cd.hex_de.Def_LL_KLEndpoint92_zeroError
-- name    : LL_KLEndpoint92_zeroError
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:39:14.192639+00:00
-- url     : https://prove2.me/theorems/cdde0035-e4f0-5111-8a7a-1c8d21f8cfdb
-- title:
--   Zero sum $\Sigma$
-- statement:
--   The unconditional sum over all distinct zeros $\rho$ of $\zeta$ with $0<\operatorname{Re}\rho<1$ of the zero summand, as a Lean tsum, which is $0$ if the family is not summable.

import Mathlib
import Definitions.hex_3f.hex_be.Def_LL_KLEndpoint92_zeroSummand

namespace LL_KLEndpoint92

noncomputable section

open Real Set MeasureTheory

noncomputable def zeroError (m : ℕ) (δ u X : ℝ) : ℝ :=
  ∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}, zeroSummand m δ u X ρ

end

end LL_KLEndpoint92


