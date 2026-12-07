-- Prove2me | solution 2 for GroundTheory.Automorphic.Sobolev.dT_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:41:57.940572+00:00
-- url     : https://prove2.me/submissions/bdfc3493-1b31-44e7-8be8-7c292604a959

import Mathlib
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n : ℕ}
theorem solution {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    dT v f x = iteratedFDeriv ℝ k f x v := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
