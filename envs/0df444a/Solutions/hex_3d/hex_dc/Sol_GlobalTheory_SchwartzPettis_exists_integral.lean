-- Prove2me | solution 1 for GlobalTheory.SchwartzPettis.exists_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:20:46.990697+00:00
-- url     : https://prove2.me/submissions/6062c739-5d0c-410b-8415-db1a3ba21a1a

import Mathlib
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Theorems.hex_cd.hex_39.Thm_GlobalTheory_SchwartzPettis_aesm_contMap
import Theorems.hex_e5.hex_39.Thm_GlobalTheory_SchwartzPettis_wD_infty
import Theorems.hex_1e.hex_f1.Thm_GlobalTheory_SchwartzPettis_norm_wD
import Theorems.hex_18.hex_47.Thm_GlobalTheory_SchwartzPettis_exists_factor
import Theorems.hex_e5.hex_91.Thm_GlobalTheory_SchwartzPettis_iter_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchwartzPettis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {T : Type} [MeasurableSpace T] {μ : Measure T}
namespace GlobalTheory.SchwartzPettis
theorem _root_.solution (f : T → 𝓢(V, ℂ)) (hm : ∀ y, AEStronglyMeasurable (fun t => f t y) μ)
    (hb : ∀ k n, ∃ b : T → ℝ, Integrable b μ ∧ ∀ t, SchwartzMap.seminorm ℂ k n (f t) ≤ b t) :
    ∃ g : 𝓢(V, ℂ), (∀ y, g y = ∫ t, f t y ∂μ) ∧
      ∀ L : 𝓢(V, ℂ) →L[ℂ] ℂ, Integrable (fun t => L (f t)) μ ∧ L g = ∫ t, L (f t) ∂μ := by
  have hI := iter_integral f hm (hb 0)
  choose b hbi hb using hb
  haveI : SecondCountableTopology (OnePoint V) :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (Module.finrank ℝ V + 1)) (V := V) (by simp)).secondCountableTopology
  haveI : ∀ n, SecondCountableTopology (V [×n]→L[ℝ] ℂ) := fun n => by
    haveI : FiniteDimensional ℝ (V [×n]→L[ℝ] ℂ) :=
      Module.Finite.of_injective ContinuousMultilinearMap.toMultilinearMapLinear ContinuousMultilinearMap.toMultilinearMap_injective
    haveI := FiniteDimensional.proper_real (V [×n]→L[ℝ] ℂ)
    infer_instance
  have hw : ∀ k n, Integrable (fun t => wD k n (f t)) μ := fun k n => by
    refine (hbi k n).mono' (aesm_contMap _ fun x => ?_) (Eventually.of_forall fun t => (norm_wD k n _).le.trans (hb k n t))
    induction x using OnePoint.rec with
    | infty => exact aestronglyMeasurable_const
    | coe x => exact ((hI n).1 x).const_smul (‖x‖ ^ k)
  have hx : ∀ k n (x : V), ‖x‖ ^ k • iteratedFDeriv ℝ n (fun y => ∫ t, f t y ∂μ) x = (∫ t, wD k n (f t) ∂μ) x := fun k n x => by
    rw [ContinuousMap.integral_apply (hw k n), (hI n).2.1, ← integral_smul]
    rfl
  let g : 𝓢(V, ℂ) := ⟨fun y => ∫ t, f t y ∂μ, contDiff_of_differentiable_iteratedFDeriv fun n _ => (hI n).2.2,
    fun k n => ⟨‖∫ t, wD k n (f t) ∂μ‖, fun x => by
      have := (∫ t, wD k n (f t) ∂μ).norm_coe_le_norm (x : OnePoint V)
      rwa [← hx, norm_smul, norm_pow, norm_norm] at this⟩⟩
  have hg : ∀ k n, wD k n g = ∫ t, wD k n (f t) ∂μ := fun k n => by
    ext1 x
    induction x using OnePoint.rec with
    | infty => rw [ContinuousMap.integral_apply (hw k n)]; simp only [wD_infty, integral_zero]
    | coe x => exact hx k n x
  refine ⟨g, fun _ => rfl, fun L => ?_⟩
  obtain ⟨s, L', hL⟩ := exists_factor L
  have hi : Integrable (fun t (i : s) => wD i.1.1 i.1.2 (f t)) μ := Integrable.of_eval fun i => hw _ _
  simp only [hL]
  refine ⟨L'.integrable_comp hi, ?_⟩
  rw [L'.integral_comp_comm hi]
  congr 1
  funext i
  rw [hg, eval_integral fun i : s => hw i.1.1 i.1.2]
end GlobalTheory.SchwartzPettis
