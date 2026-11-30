-- Prove2me | Definitions.hex_75.hex_ed.Def_actuarial_ruTerminalExponentialMean
-- name    : actuarial_ruTerminalExponentialMean
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T11:30:38.673109+00:00
-- url     : https://prove2.me/theorems/75ed70c9-b7e9-4691-8280-d64609953653
-- title:
--   Ruin events and finite-horizon Lundberg bound: ruTerminalExponentialMean
-- statement:
--   Expected exponential of negative stopped reserve, used in the Lundberg bound under a supermartingale hypothesis.
--
--   Mathematical relation:
--
--   $$
--   ruMean p (fun ω => ruExponential R (terminal ω))
--   $$
--   This is an original derived actuarial definition with explicit cashflow timing and mathematical domain.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 18 and 23, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://ocw.mit.edu/courses/18-440-probability-and-random-variables-spring-2014/resources/mit18_440s14_lecture35/. The proposed model is rooted in Promislow chapter 18 and 23. The target Lean identity is an original derivation, not a verbatim published result. Published source page 426 gives the thematic chapter context, rather than an exact statement of this new formal theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_bd.hex_00.Def_actuarial_ruMean
import Definitions.hex_b4.hex_ca.Def_actuarial_ruExponential

namespace ActuarialValuation

noncomputable def ruTerminalExponentialMean {m : ℕ} (p : Fin m → ℝ) (R : ℝ) (terminal : Fin m → ℝ) : ℝ := ruMean p (fun ω => ruExponential R (terminal ω))

end ActuarialValuation


