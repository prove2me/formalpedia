-- Prove2me | Definitions.hex_2e.hex_47.Def_actuarial_ratRelativity
-- name    : actuarial_ratRelativity
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T08:44:04.933632+00:00
-- url     : https://prove2.me/theorems/2e47dea2-a75e-4639-8142-354266693bc8
-- title:
--   Class relativities and aggregate technical premium: ratRelativity
-- statement:
--   Class relativity normalises expected per-exposure cost by a strictly positive reference cost. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   r_i=c_i/c_0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 1. Actuarial Standards Board, ASOP 53 Estimating Future Costs for Prospective Property/Casualty Risk Transfer and Risk Retention (2017), Section 3.7, https://www.actuarialstandardsboard.org/asops/estimating-future-costs-prospective-propertycasualty-risk-transfer-risk-retention/; Casualty Actuarial Society, Basic Ratemaking presentation (2012), https://www.airc.org.tw/newsfiles/BasicRatemakingI.pdf. Parent topic: General insurance loss-cost pricing, exposure-weighted class relativities and exact pure premium calibration. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuarialstandardsboard.org/asops/estimating-future-costs-prospective-propertycasualty-risk-transfer-risk-retention/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def ratRelativity (classCost baseCost : ℝ) : ℝ := classCost / baseCost

end ActuarialValuation


