-- Prove2me | Definitions.hex_e9.hex_84.Def_actuarial_crRiskfreeBond
-- name    : actuarial_crRiskfreeBond
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T19:00:52.791993+00:00
-- url     : https://prove2.me/theorems/e9849712-3898-4937-a6d0-59137a18f3a7
-- title:
--   Finite default risk premiums and risk-neutral debt pricing: crRiskfreeBond
-- statement:
--   Default-free discounted promise for the same maturity. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   B_0=e^{-rT}\mathbb E^{\mathbb Q}[\min(V_T,D)]
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 451. Robert C. Merton (1974), On the Pricing of Corporate Debt, Journal of Finance 29(2), 449–470, https://doi.org/10.1111/j.1540-6261.1974.tb03058.x; Jarrow, Lando and Turnbull (1997), Markov Model for the Term Structure of Credit Risk Spreads, https://doi.org/10.1093/rfs/10.2.481. Parent topic: Merton-style terminal firm assets, debt/equity limited liability, credit spread and absorbing finite-state rating transition and default-recovery bond cashflows. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1111/j.1540-6261.1974.tb03058.x

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ActuarialValuation

noncomputable def crRiskfreeBond (debt discount : ℝ) : ℝ := debt*discount

end ActuarialValuation


