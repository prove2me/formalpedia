-- Prove2me | Definitions.hex_72.hex_1a.Def_actuarial_nhGenerator
-- name    : actuarial_nhGenerator
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T17:58:22.657074+00:00
-- url     : https://prove2.me/theorems/721a9748-2546-4544-bc71-219df6cfd6ad
-- title:
--   Nonstationary intensity, exact absorption and generator conservation: nhGenerator
-- statement:
--   Three-state absorbing generator with nonstationary exit intensities. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \lambda(t)=a+bt,\quad H(t)=at+\frac{bt^2}{2}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 30. S. David Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 19, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Frederik Møller and colleagues, Multi-state modeling in the mathematics of life insurance, https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd20cf.pdf; Buchardt, Møller and Schmidt (2015), https://doi.org/10.1080/03461238.2013.879919. Parent topic: Nonstationary linear hazard, competing exits, absorbing three-state transition laws and differentiable integral prospective reserves. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd20cf.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_57.hex_57.Def_actuarial_nhIntensity

namespace ActuarialValuation

noncomputable def nhGenerator (a b p t : ℝ) (i j : Fin 3) : ℝ := if i=0 then (if j=0 then -nhIntensity a b t else if j=1 then p*nhIntensity a b t else (1-p)*nhIntensity a b t) else 0

end ActuarialValuation


