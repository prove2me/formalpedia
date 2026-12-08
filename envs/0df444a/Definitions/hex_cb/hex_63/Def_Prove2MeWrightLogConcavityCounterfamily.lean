-- Prove2me | Definitions.hex_cb.hex_63.Def_Prove2MeWrightLogConcavityCounterfamily
-- name    : Prove2MeWrightLogConcavityCounterfamily
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:36:48.200897+00:00
-- url     : https://prove2.me/theorems/cb6343f4-f779-51c3-a138-edc37de03f12
-- title:
--   Ferreira–Simon Wright log-concavity counterexamples at boundary and interior parameters — definitions
-- statement:
--   The Wright density and threshold use the reciprocal gamma function, with value zero at its poles under the real gamma convention. The symmetric midpoint test uses two positive points around one half.
-- source:
--   Ferreira and Simon, On the log-concavity of the Wright function, §6.4, first implication, https://arxiv.org/pdf/2212.07974v2

import Mathlib

namespace Prove2MeWrightLogConcavityCounterfamily

noncomputable def density (a b x : ℝ) : ℝ :=
  Real.Gamma (a+b) *
    ∑' n : ℕ, (-x)^n / ((n.factorial : ℝ)*Real.Gamma (b-a*n))

noncomputable def thresholdExpression (a b : ℝ) : ℝ :=
  ((Real.Gamma (b-a))⁻¹)^2 -
    ((Real.Gamma b) * Real.Gamma (b-2*a))⁻¹

def MidpointFailure (a b : ℝ) : Prop :=
  ∃ h : ℝ, 0<h ∧ h<1/2 ∧
    (density a b (1/2))^2 < density a b (1/2-h) * density a b (1/2+h)

end Prove2MeWrightLogConcavityCounterfamily


