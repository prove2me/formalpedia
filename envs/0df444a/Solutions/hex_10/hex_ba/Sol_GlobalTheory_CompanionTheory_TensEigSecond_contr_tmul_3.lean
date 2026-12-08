-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.TensEigSecond.contr_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:51.942406+00:00
-- url     : https://prove2.me/submissions/27240799-5052-4b86-a04e-21f834205fdc

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_32.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensEigSecond
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem solution (a : V) (b : W) (l : Module.Dual ℂ V) : contr (a ⊗ₜ[ℂ] b) l = l a • b := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold contr; first | rfl | ring | abel | norm_num | simp_all | grind)
