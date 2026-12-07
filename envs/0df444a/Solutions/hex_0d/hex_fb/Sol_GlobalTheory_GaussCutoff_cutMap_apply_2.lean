-- Prove2me | solution 2 for GlobalTheory.GaussCutoff.cutMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:35:48.974491+00:00
-- url     : https://prove2.me/submissions/120b9392-f9c3-4280-b127-e0ba81104bd1

import Mathlib
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureWideGaussianMulSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FourierTransform MeasureTheory Filter Topology
open scoped ContDiff Nat SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.GaussCutoff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem solution (h : 𝓢(E, ℂ)) (c : ℝ) (hc : |c| ≤ 1) (y : E) :
    cutMap h c hc y = cutErr c y * h y := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
