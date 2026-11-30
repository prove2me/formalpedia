-- Prove2me | Definitions.hex_f2.hex_e0.Def_actuarial_cm1ThieleReserve
-- name    : actuarial_cm1ThieleReserve
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-09T22:47:31.796295+00:00
-- url     : https://prove2.me/theorems/f2e012b4-4bca-44a8-9de1-6a047fce2b6f
-- title:
--   Insurance net outgo and prospective reserves: cm1ThieleReserve
-- statement:
--   Prospective life reserve of an n-year term insurance with constant forces, continuous premium and end-of-term reserve zero. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   V(t)=(\mu B-P)\frac{1-e^{-(\delta+\mu)(T-t)}}{\delta+\mu}
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2020), Policy Values, Chapter 7, printed page 250, Thiele's differential equation. Encyclopedia of Mathematics, Thiele differential equation, https://encyclopediaofmath.org/wiki/Thiele_differential_equation; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2020), Policy values and Thiele, https://www.kriso.ee/actuarial-mathematics-life-contingent-risks-3rd-db-9781108478083.html; Oxford Mathematics actuarial reserves and Thiele lecture, https://www.stats.ox.ac.uk/~winkel/bs4b11.pdf. Parent topic: Continuous force of interest and mortality, constant-force prospective reserves, Thiele's differential equation and terminal condition. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Additional IFoA source syllabus: https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_59.hex_f1.Def_actuarial_cm1ForceTermFactor
import Definitions.hex_54.hex_32.Def_actuarial_cm1ForceNetOutgo

namespace ActuarialValuation

noncomputable def cm1ThieleReserve (δ μ benefit premium T t : ℝ) : ℝ := cm1ForceNetOutgo μ benefit premium * cm1ForceTermFactor δ μ T t

end ActuarialValuation


