-- Prove2me | Definitions.hex_9e.hex_c4.Def_actuarial_utPremium
-- name    : actuarial_utPremium
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T19:00:28.699323+00:00
-- url     : https://prove2.me/theorems/9ec4682c-3f94-446c-9c0d-82e2116eb797
-- title:
--   Actuarial insurance certainty equivalents and premium indifference: utPremium
-- statement:
--   CARA certainty-equivalent insurance premium for nonzero risk aversion. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \pi_a(X)=\frac{1}{a}\log\mathbb E[e^{aX}]
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 122. J. W. Pratt, Risk Aversion in the Small and in the Large, Econometrica (1964), https://doi.org/10.2307/1913738; Rothschild and Stiglitz, Increasing Risk I (1970), https://doi.org/10.1016/0022-0531(70)90038-4. Parent topic: CARA utility, Arrow-Pratt aversion, finite-scenario expected insurance utility, exact entropic premium indifference and monotone coupling risk orders. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.2307/1913738

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_d4.hex_19.Def_actuarial_utLossMoment

namespace ActuarialValuation

noncomputable def utPremium {n : ℕ} (p : Fin n → ℝ) (loss : Fin n → ℝ) (a : ℝ) : ℝ := Real.log (utLossMoment p loss a)/a

end ActuarialValuation


