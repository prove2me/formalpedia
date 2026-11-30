-- Prove2me | Definitions.hex_03.hex_11.Def_actuarial_utCARASecond
-- name    : actuarial_utCARASecond
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T18:59:12.81706+00:00
-- url     : https://prove2.me/theorems/0311e3b9-4a74-4d5c-99b0-9fa95e964371
-- title:
--   Expected exponential utility and absolute risk aversion: utCARASecond
-- statement:
--   CARA second derivative is negative for nonzero risk aversion. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   u_a(w)=-e^{-aw},\quad A(w)=-u''_a(w)/u'_a(w)=a
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 122. J. W. Pratt, Risk Aversion in the Small and in the Large, Econometrica (1964), https://doi.org/10.2307/1913738; Rothschild and Stiglitz, Increasing Risk I (1970), https://doi.org/10.1016/0022-0531(70)90038-4. Parent topic: CARA utility, Arrow-Pratt aversion, finite-scenario expected insurance utility, exact entropic premium indifference and monotone coupling risk orders. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.2307/1913738

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ActuarialValuation

noncomputable def utCARASecond (a wealth : ℝ) : ℝ := -(a^2)*Real.exp (-a*wealth)

end ActuarialValuation


