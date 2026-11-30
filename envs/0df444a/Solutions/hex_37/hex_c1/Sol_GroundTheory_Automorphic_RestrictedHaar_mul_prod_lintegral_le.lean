-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.mul_prod_lintegral_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:32:36.717992+00:00
-- url     : https://prove2.me/submissions/c640d16e-cd4d-429f-854e-937994332e5b

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Theorems.hex_3c.hex_19.Thm_GroundTheory_Automorphic_RestrictedHaar_setLIntegral_box
import Theorems.hex_20.hex_40.Thm_GroundTheory_Automorphic_RestrictedHaar_finprod_eq_prod_of_mem_box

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
  [∀ i, LocallyCompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
namespace GroundTheory.Automorphic.RestrictedHaar
theorem _root_.solution (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (hCc : ∀ i, IsCompact (C i : Set (G i))) (μ : Measure (Πʳ i, [G i, (C i : Set (G i))]))
    [μ.IsHaarMeasure] (ν : ∀ i, Measure (G i)) [∀ i, (ν i).IsHaarMeasure] (hν : ∀ i, ν i (C i) = 1)
    (F : ∀ i, G i → ℂ) (hF : ∀ i, Measurable (F i)) {T : Finset ι}
    (hT : ∀ i ∉ T, ∀ c ∈ C i, F i c = 1)
    (Φ : Πʳ i, [G i, (C i : Set (G i))] → ℂ) (hΦ : ∀ x, Φ x = ∏ᶠ i, F i (x i)) :
    μ {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} * ∏ i ∈ T, ∫⁻ y, ‖F i y‖ₑ ∂ν i ≤
      ∫⁻ x, ‖Φ x‖ₑ ∂μ := by
  rw [← setLIntegral_box C hCo hCc μ ν hν F hF T Φ fun x hx ↦ by
    rw [hΦ x]; exact finprod_eq_prod_of_mem_box C hT hx]
  exact setLIntegral_le_lintegral _ _
end GroundTheory.Automorphic.RestrictedHaar
