-- Prove2me | solution 1 for PositivityTheory.ResPlug.WeightsCompactStabilizer.support_strictTransform_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:39:01.460009+00:00
-- url     : https://prove2.me/submissions/8b9cf66c-7e2f-4292-b40a-dfcc145e15fa

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_f3.hex_3f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_TransformedBoundaryComponents
import Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
import Definitions.hex_e3.hex_71.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_SupportStrictTransformUnion
import Theorems.hex_a7.hex_84.Thm_PositivityTheory_ResPlug_WeightsCompactStabilizer_strictTransform_eq_blowup
import Theorems.hex_d2.hex_61.Thm_FunctorialResolution_EmbeddedResolution_mem_support_strictTransform_iff_of_notMem_support
import Theorems.hex_bf.hex_d9.Thm_FunctorialResolution_EmbeddedResolution_support_strictTransform_subset_preimage


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.WeightsCompactStabilizer
open FunctorialResolution
namespace PositivityTheory.ResPlug.WeightsCompactStabilizer
theorem _root_.solution {X X₁ : Scheme.{0}} [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    ((strictTransform π Z D).support : Set X₁) ∪ π.base ⁻¹' (Z.support : Set X) =
      π.base ⁻¹' (D.support : Set X) ∪ π.base ⁻¹' (Z.support : Set X) := by
  rw [strictTransform_eq_blowup]
  apply Set.Subset.antisymm
  · refine Set.union_subset_union_left _ ?_
    exact EmbeddedResolution.support_strictTransform_subset_preimage π Z D
  · rintro x (hx | hx)
    · by_cases hz : π.base x ∈ (Z.support : Set X)
      · exact Or.inr hz
      · exact Or.inl ((EmbeddedResolution.mem_support_strictTransform_iff_of_notMem_support π Z D x hz).2 hx)
    · exact Or.inr hx
end PositivityTheory.ResPlug.WeightsCompactStabilizer
