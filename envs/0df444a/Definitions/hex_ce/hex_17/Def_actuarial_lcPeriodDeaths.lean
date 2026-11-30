-- Prove2me | Definitions.hex_ce.hex_17.Def_actuarial_lcPeriodDeaths
-- name    : actuarial_lcPeriodDeaths
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T09:29:02.435143+00:00
-- url     : https://prove2.me/theorems/ce17a26e-ecc2-48db-9cad-a29b8fb28d95
-- title:
--   Projected cohort survival and one-period insured loss: lcPeriodDeaths
-- statement:
--   Expected annual deaths are exposed expected survivors times their one-year death probability. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   d=lq
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 659. Ronald D. Lee and Lawrence R. Carter, Modeling and Forecasting U.S. Mortality, Journal of the American Statistical Association 87 (1992), pp. 659–671, https://doi.org/10.1080/01621459.1992.10475265; U.S. Social Security Administration, Out-of-Sample Performance of Stochastic Methods in Forecasting Age-Specific Mortality Rates (2008), https://www.ssa.gov/policy/docs/workingpapers/wp111.html. Parent topic: Age-period Lee-Carter mortality surface, log-linear mortality rate ratios, finite deterministic projection and cohort survival valuation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1080/01621459.1992.10475265

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ActuarialValuation

noncomputable def lcPeriodDeaths (lives q : ℝ) : ℝ := lives*q

end ActuarialValuation


