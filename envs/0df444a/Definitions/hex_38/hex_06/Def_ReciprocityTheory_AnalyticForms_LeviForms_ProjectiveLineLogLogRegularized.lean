-- Prove2me | Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
-- name    : ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:38:42.817908+00:00
-- url     : https://prove2.me/theorems/380644f4-b359-4874-b153-8eebb37fc772
-- title:
--   Projective Line Log Log Regularized
-- statement:
--   Definitions and structural lemmas for Projective Line Log Log Regularized, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineLogLogRegularized.lean

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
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
def projectiveLineLogLog (y : OnePoint ℂ) : ℝ := -Real.log (rW fsPot projectiveLinePairSection y)
def projectiveLineLogLogRegularized (t : ℝ) (y : OnePoint ℂ) : ℝ :=
  if projectiveLinePairSection y y = 0 then -Real.log (Real.log (1 / t)) else
    ReciprocityTheory.AnForm.A.regMax (epsT 1 t) ![projectiveLineLogLog y, -Real.log (Real.log (1 / t))]
def ProjectiveLineLogLogInhabited : Prop :=
  (∀ y, logNormSec fsPot projectiveLinePairSection y ≤ 0) ∧ IsSingWeight p1 fsPot projectiveLinePairSection fsPot projectiveLineLogLog 1 ∧
    ∃ C t₀ : ℝ, IsRegFamily p1 fsPot fsPot projectiveLinePairSection fsPot projectiveLineLogLog projectiveLineLogLogRegularized C t₀ ∧
      IsRegFamilyC2 p1 projectiveLinePairSection projectiveLineLogLog projectiveLineLogLogRegularized
end
end ReciprocityTheory.AnForm.P


