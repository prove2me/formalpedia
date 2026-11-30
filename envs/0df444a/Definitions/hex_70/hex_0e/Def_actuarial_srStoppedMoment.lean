-- Prove2me | Definitions.hex_70.hex_0e.Def_actuarial_srStoppedMoment
-- name    : actuarial_srStoppedMoment
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T18:03:43.354815+00:00
-- url     : https://prove2.me/theorems/700e7b8a-29f0-4a2b-a79f-c812694c60c4
-- title:
--   Stopped exponential-loss process and conditional Lundberg capital bound: srStoppedMoment
-- statement:
--   True stopped exponential moment, an optional-stopping input distinct from ruin probability. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \mathbb{E}[M_{\tau\wedge N}]\le1\ \Longrightarrow\ \psi_N(u)\le e^{-Ru}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. S. David Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 23, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Hanspeter Schmidli, Risk Theory (2017), https://link.springer.com/book/10.1007/978-3-319-72005-0; probability ruin bound overview https://www.mdpi.com/2227-9091/12/2/28. Parent topic: Actual compound-Poisson embedded arrival paths, measurable first ruin events, disjoint first-hit times, deficit and conditional stopped-exponential Lundberg bound. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.mdpi.com/2227-9091/12/2/28

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_de.hex_b4.Def_actuarial_srStoppedExp

namespace ActuarialValuation

noncomputable def srStoppedMoment {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (R u c : ℝ) (W Y : ℕ → Ω → ℝ) (N : ℕ) : ℝ := ∫ ω, srStoppedExp R u c W Y N ω ∂μ

end ActuarialValuation


