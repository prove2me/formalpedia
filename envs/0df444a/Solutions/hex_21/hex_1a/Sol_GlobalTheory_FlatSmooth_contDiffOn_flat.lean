-- Prove2me | solution 1 for GlobalTheory.FlatSmooth.contDiffOn_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:11:54.592887+00:00
-- url     : https://prove2.me/submissions/fb9e997f-9df5-4376-813c-a7ee0c0d98c0

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Theorems.hex_24.hex_15.Thm_GlobalTheory_FlatSmooth_contDiffOn_inv_real
import Theorems.hex_e8.hex_99.Thm_GlobalTheory_FlatSmooth_contDiffOn_tau

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatSmooth
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.FlatSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) : ContDiffOn ℝ ∞ (flat τ) (cov B g) := by
  have hre : ∀ i j, ContDiffOn ℝ ∞ (fun P : Pt E g => (τ P.1 i j).re) (cov B g) := fun i j =>
    Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_tau hτ i j)
  have him : ∀ i j, ContDiffOn ℝ ∞ (fun P : Pt E g => (τ P.1 i j).im) (cov B g) := fun i j =>
    Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_tau hτ i j)
  have hinv : ∀ i j, ContDiffOn ℝ ∞ (fun P : Pt E g => ((τ P.1).map Complex.im)⁻¹ i j)
      (cov B g) := fun i j =>
    contDiffOn_inv_real (fun a b => him a b)
      (fun P hP => (hτ.2.2 P.1 hP.1).2.det_pos.ne') i j
  have hzr : ∀ i, ContDiffOn ℝ ∞ (fun P : Pt E g => (P.2 i).re) (cov B g) := fun i =>
    (Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ i).comp contDiff_snd)).contDiffOn
  have hzi : ∀ i, ContDiffOn ℝ ∞ (fun P : Pt E g => (P.2 i).im) (cov B g) := fun i =>
    (Complex.imCLM.contDiff.comp ((contDiff_apply ℝ ℂ i).comp contDiff_snd)).contDiffOn
  refine contDiffOn_pi.2 fun k => ?_
  cases k with
  | inl i =>
    simp only [flat, flatOf, Sum.elim_inl, Matrix.vecMul, dotProduct]
    exact ContDiffOn.sum fun j _ => (hzi j).mul (hinv j i)
  | inr i =>
    simp only [flat, flatOf, Sum.elim_inr, Matrix.vecMul, dotProduct, Pi.sub_apply]
    exact (hzr i).sub (ContDiffOn.sum fun j _ =>
      (ContDiffOn.sum fun l _ => (hzi l).mul (hinv l j)).mul (hre j i))
end GlobalTheory.FlatSmooth
