-- Prove2me | solution 1 for GlobalTheory.BundleExt.gs_eq_of_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:49.398031+00:00
-- url     : https://prove2.me/submissions/0eb3a068-bd63-4702-b63f-5b32f7cdb9af

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BundleExt
open TopologicalSpace
variable {X₀ X Y : Scheme.{0}}
namespace GlobalTheory.BundleExt
theorem _root_.solution [IsIntegral X] {U V : X.Opens} {a : Γ(X, U)} {b : Γ(X, V)} {y : X} (hU : y ∈ U)
    (hV : y ∈ V) (h : gs (𝟙 X) y U a = gs (𝟙 X) y V b) {Z : Scheme.{0}} (f : Z ⟶ X) (z : Z) (h₁ : f z ∈ U)
    (h₂ : f z ∈ V) : gs f z U a = gs f z V b := by
  have hm : y ∈ U ⊓ V := ⟨hU, hV⟩
  have hz : f z ∈ U ⊓ V := ⟨h₁, h₂⟩
  rw [← gs_res _ y inf_le_left hm a, ← gs_res _ y inf_le_right hm b, gs_eq _ y _ hm, gs_eq _ y _ hm] at h
  have e := germ_injective_of_isIntegral X y hm h
  rw [← gs_res f z inf_le_left hz a, ← gs_res f z inf_le_right hz b]
  exact congrArg _ e
end GlobalTheory.BundleExt
