-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.finprod_eq_prod_of_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:35.636394+00:00
-- url     : https://prove2.me/submissions/2cfd7a90-9b72-4bcf-af38-5e474beeb352

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct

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
theorem _root_.solution {F : ∀ i, G i → ℂ} {T : Finset ι} (hT : ∀ i ∉ T, ∀ c ∈ C i, F i c = 1)
    {x : Πʳ i, [G i, (C i : Set (G i))]} (hx : x ∈ box C T) :
    ∏ᶠ i, F i (x i) = ∏ i ∈ T, F i (x i) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ ?_
  by_contra hiT
  exact hi (hT i hiT _ (hx i hiT))
end GroundTheory.Automorphic.RestrictedHaar
