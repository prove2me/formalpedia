-- Prove2me | solution 3 for GroundTheory.Automorphic.Sobolev.translate_apply_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:32.323271+00:00
-- url     : https://prove2.me/submissions/493057e5-7ac6-4275-ad48-c759ed12d417

import Mathlib
import Definitions.hex_49.hex_f5.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevMollifier
import Definitions.hex_0f.hex_f9.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevFriedrichs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
theorem solution (h : E) (u : 𝓢'(E, F)) (φ : 𝓢(E, ℂ)) :
    translate F h u φ = u (SchwartzMap.compSubConstCLM ℂ (-h) φ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold translate; try unfold SchwartzMap.compSubConstCLM; first | rfl | simp_all | ring | omega | grind | aesop)
