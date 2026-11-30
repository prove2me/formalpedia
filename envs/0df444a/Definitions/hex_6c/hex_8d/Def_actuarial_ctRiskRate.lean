-- Prove2me | Definitions.hex_6c.hex_8d.Def_actuarial_ctRiskRate
-- name    : actuarial_ctRiskRate
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T15:46:28.79644+00:00
-- url     : https://prove2.me/theorems/6c8d1e0b-2e54-4a69-a9a0-8ab302fb845f
-- title:
--   Prospective reserve, death and running benefits: ctRiskRate
-- statement:
--   Discount plus mortality force for an alive prospective liability. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \begin{aligned}\text{Discount plus mortality force for an alive prospective} \\ \text{liability.}\end{aligned}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 324. Promislow (2015), Fundamentals of Actuarial Mathematics, Chapter 19, sections 19.3–19.6, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Norberg and colleagues, Markov models and Thiele's integral equations for the prospective reserve (1997), https://doi.org/10.1016/S0167-6687(97)00020-6; Buchardt, Møller and Schmidt (2015), https://doi.org/10.1080/03461238.2013.879919. Parent topic: Finite actuarial multi-state generator conservation, continuous-time mortality transition matrices, and an analytically derived absorbing-state prospective reserve equation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.sciencedirect.com/science/article/pii/S0167668797000206

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ActuarialValuation

noncomputable def ctRiskRate (delta mu : ℝ) : ℝ := delta+mu

end ActuarialValuation


