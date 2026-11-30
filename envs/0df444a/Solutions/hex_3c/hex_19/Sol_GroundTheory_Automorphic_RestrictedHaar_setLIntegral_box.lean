-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.setLIntegral_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:31:24.226856+00:00
-- url     : https://prove2.me/submissions/403ab8fe-1a1a-4b59-b031-d5c2a7307861

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Theorems.hex_7c.hex_00.Thm_GroundTheory_Automorphic_RestrictedHaar_lintegral_fintype_prod_eq_prod
import Theorems.hex_21.hex_14.Thm_GroundTheory_Automorphic_RestrictedHaar_continuous_proj
import Theorems.hex_84.hex_93.Thm_GroundTheory_Automorphic_RestrictedHaar_isOpen_box
import Theorems.hex_9c.hex_79.Thm_GroundTheory_Automorphic_RestrictedHaar_projMeasure_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
variable [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
variable [∀ i, LocallyCompactSpace (G i)]
namespace GroundTheory.Automorphic.RestrictedHaar
theorem _root_.solution (hCo : ∀ i, IsOpen (C i : Set (G i))) (hCc : ∀ i, IsCompact (C i : Set (G i)))
    (μ : Measure (Πʳ i, [G i, (C i : Set (G i))])) [μ.IsHaarMeasure] (ν : ∀ i, Measure (G i))
    [∀ i, (ν i).IsHaarMeasure] (hν : ∀ i, ν i (C i) = 1) (F : ∀ i, G i → ℂ)
    (hF : ∀ i, Measurable (F i)) (T : Finset ι) (Φ : Πʳ i, [G i, (C i : Set (G i))] → ℂ)
    (hΦ : ∀ x ∈ box C T, Φ x = ∏ i ∈ T, F i (x i)) :
    ∫⁻ x in (box C T : Set (Πʳ i, [G i, (C i : Set (G i))])), ‖Φ x‖ₑ ∂μ =
      μ {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} * ∏ i ∈ T, ∫⁻ y, ‖F i y‖ₑ ∂ν i := by
  have hb := (isOpen_box C hCo T).measurableSet
  have hmeas : Measurable fun a : (i : T) → G i ↦ ∏ i : T, ‖F i (a i)‖ₑ :=
    Finset.measurable_prod _ fun i _ ↦ ((hF i).comp (measurable_pi_apply i)).enorm
  calc ∫⁻ x in (box C T : Set (Πʳ i, [G i, (C i : Set (G i))])), ‖Φ x‖ₑ ∂μ =
        ∫⁻ x in (box C T : Set (Πʳ i, [G i, (C i : Set (G i))])),
          (fun a : (i : T) → G i ↦ ∏ i : T, ‖F i (a i)‖ₑ) (proj C T x) ∂μ := by
        refine setLIntegral_congr_fun hb fun x hx ↦ ?_
        rw [hΦ x hx, ← Finset.prod_coe_sort T]
        simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
        rfl
    _ = ∫⁻ a, ∏ i : T, ‖F i (a i)‖ₑ ∂projMeasure C μ T := by
        rw [projMeasure, lintegral_map hmeas (continuous_proj C T).measurable]
    _ = _ := by
        rw [projMeasure_eq C hCo hCc μ ν hν T, lintegral_smul_measure,
          lintegral_fintype_prod_eq_prod (fun i : T ↦ fun y ↦ ‖F i y‖ₑ) (fun i ↦ (hF i).enorm),
          Finset.prod_coe_sort T (fun i ↦ ∫⁻ y, ‖F i y‖ₑ ∂ν i), smul_eq_mul]
end GroundTheory.Automorphic.RestrictedHaar
