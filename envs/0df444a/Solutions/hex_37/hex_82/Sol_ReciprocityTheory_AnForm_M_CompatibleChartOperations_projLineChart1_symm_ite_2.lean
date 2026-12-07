-- Prove2me | solution 2 for ReciprocityTheory.AnForm.M.CompatibleChartOperations.projLineChart1_symm_ite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:45.767491+00:00
-- url     : https://prove2.me/submissions/078b7b12-9bae-48e0-ad36-1e9587c8605d

import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_f4.hex_a4.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HomogeneousLiftHolomorphicOnSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open OnePoint
noncomputable section
open ReciprocityTheory.AnForm.M.CompatibleChartOperations
open scoped Classical
theorem solution (t : Fin 1 → ℂ) :
    projectiveLineChartAtInfinity.symm t = if t 0 = 0 then ∞ else (((t 0)⁻¹ : ℂ) : OnePoint ℂ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
