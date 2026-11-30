-- Prove2me | Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
-- name    : ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:24:51.992279+00:00
-- url     : https://prove2.me/theorems/17859b67-129d-4c13-8d26-8a71696c98cd
-- title:
--   Proj Line Chart Target
-- statement:
--   Definitions and structural lemmas for Proj Line Chart Target, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
def llT (t : ℝ) (y : OnePoint ℂ) : ℝ :=
  if projectiveLinePairSection y y = 0 then -Real.log (Real.log (1 / t)) else
    ReciprocityTheory.AnForm.A.regMax (epsT 1 t) ![llw y, -Real.log (Real.log (1 / t))]
abbrev T0 : ℝ := Real.exp (-Real.exp (Real.exp 1))
section RM
open ReciprocityTheory.AnForm.A
end RM
end
end ReciprocityTheory.AnForm.P


