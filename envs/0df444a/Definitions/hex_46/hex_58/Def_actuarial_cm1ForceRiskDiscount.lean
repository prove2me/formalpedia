-- Prove2me | Definitions.hex_46.hex_58.Def_actuarial_cm1ForceRiskDiscount
-- name    : actuarial_cm1ForceRiskDiscount
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-09T22:45:35.331849+00:00
-- url     : https://prove2.me/theorems/46583967-38f8-4d1d-8441-a8210a105248
-- title:
--   Continuous survival and discount: cm1ForceRiskDiscount
-- statement:
--   Combined survival-contingent discount factor for a constant mortality and interest force. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   w(t)=e^{-(\delta+\mu)t}
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2020), Policy Values, Chapter 7, printed page 250, Thiele's differential equation. Encyclopedia of Mathematics, Thiele differential equation, https://encyclopediaofmath.org/wiki/Thiele_differential_equation; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2020), Policy values and Thiele, https://www.kriso.ee/actuarial-mathematics-life-contingent-risks-3rd-db-9781108478083.html; Oxford Mathematics actuarial reserves and Thiele lecture, https://www.stats.ox.ac.uk/~winkel/bs4b11.pdf. Parent topic: Continuous force of interest and mortality, constant-force prospective reserves, Thiele's differential equation and terminal condition. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Additional IFoA source syllabus: https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace ActuarialValuation

noncomputable def cm1ForceRiskDiscount (δ μ t : ℝ) : ℝ := Real.exp (-(δ+μ)*t)

end ActuarialValuation


