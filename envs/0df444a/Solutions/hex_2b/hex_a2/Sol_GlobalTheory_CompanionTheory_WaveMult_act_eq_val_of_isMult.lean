-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.act_eq_val_of_isMult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:00:38.534132+00:00
-- url     : https://prove2.me/submissions/31e59dc0-d14f-44f8-9240-2797e607e45c

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqSumOfKernel
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_ca.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierOnEigenfunction
import Theorems.hex_56.hex_df.Thm_GlobalTheory_CompanionTheory_WaveMult_EigAct_act_of_isKer
import Theorems.hex_42.hex_6d.Thm_GlobalTheory_CompanionTheory_WaveMult_act_eq_sum_of_kernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult
namespace GlobalTheory.CompanionTheory.WaveMult
theorem _root_.solution : LgFacts → ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n) (k : Mat n → (E.V →L[ℂ] E.V)) (val : Inf n → ℂ) (T : ℝ), IsMult μ E k val T → ∀ χ, ∀ f ∈ CE E, IsEig χ f → ∀ x ∈ GLs n, act μ E k f x = val χ • f x := by
  rintro hL n _ _ μ _ E k val T ⟨m, c, w, g, ks, h1, h2, h3⟩ χ f hf he x hx
  have h := GlobalTheory.CompanionTheory.WaveMult.act_eq_sum_of_kernel hL n μ E c ks k f (fun i => ⟨(h1 i).2.1.continuousOn, (h1 i).2.2.1⟩) h2
    hf.1.continuousOn x hx
  rw [h, h3 χ, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EigAct.act_of_isKer μ E (h1 i).2 hf he hx, smul_smul, mul_assoc]
end GlobalTheory.CompanionTheory.WaveMult
