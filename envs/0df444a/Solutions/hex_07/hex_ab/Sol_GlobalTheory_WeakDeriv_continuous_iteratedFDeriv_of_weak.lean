-- Prove2me | solution 1 for GlobalTheory.WeakDeriv.continuous_iteratedFDeriv_of_weak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:12.203156+00:00
-- url     : https://prove2.me/submissions/051843f2-8bcf-4f04-8473-4f201eb2919c

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuous
import Theorems.hex_92.hex_c1.Thm_GlobalTheory_WeakDeriv_finiteDimensional_multilinear
import Theorems.hex_50.hex_72.Thm_GlobalTheory_SchwInt_iterEvalCLM_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SchwInt.iterEvalCLM_apply



set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.WeakDeriv
namespace GlobalTheory.WeakDeriv
theorem _root_.solution {D S : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [TopologicalSpace S]
    (f : S → SchwartzMap D ℂ)
    (hf : ∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, Continuous fun s => T (f s))
    (n : ℕ) (x : D) : Continuous fun s => iteratedFDeriv ℝ n (f s) x := by
  haveI := finiteDimensional_multilinear (D := D) n
  set A := GlobalTheory.SchwInt.iterEvalCLM (V := D) n x
  let b := Module.finBasis ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin n => D) ℂ)
  let e := b.equivFunL
  have h1 : Continuous fun s => e (A (f s)) := by
    refine continuous_pi fun i => ?_
    exact hf ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (Module.finrank ℂ
      (ContinuousMultilinearMap ℝ (fun _ : Fin n => D) ℂ)) => ℂ) i).comp
      ((e : ContinuousMultilinearMap ℝ (fun _ : Fin n => D) ℂ →L[ℂ] _).comp A))
  have h2 : Continuous fun s => e.symm (e (A (f s))) := e.symm.continuous.comp h1
  simpa [A] using h2
end GlobalTheory.WeakDeriv
