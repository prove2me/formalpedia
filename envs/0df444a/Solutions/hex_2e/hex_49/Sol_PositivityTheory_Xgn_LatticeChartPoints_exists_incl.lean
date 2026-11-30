-- Prove2me | solution 1 for PositivityTheory.Xgn.LatticeChartPoints.exists_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:25:25.981637+00:00
-- url     : https://prove2.me/submissions/7a11280d-47cf-4f4b-bd01-5b82f95bc40c

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_a8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembership
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_1c.hex_0f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeChartPoints
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeChartPoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type}
namespace PositivityTheory.Xgn.LatticeChartPoints
theorem _root_.solution {O : Type} [CommRing O] [Algebra O Ω] (B : Subalgebra ℤ Ω) (R : Subalgebra O Ω)
    (h : ∀ a ∈ B, a ∈ R) : ∃ φ : B →+* R, ∀ t : B, ((φ t : R) : Ω) = t :=
  ⟨{ toFun := fun t => ⟨t.1, h _ t.2⟩
     map_one' := Subtype.ext rfl
     map_mul' := fun _ _ => Subtype.ext rfl
     map_zero' := Subtype.ext rfl
     map_add' := fun _ _ => Subtype.ext rfl }, fun _ => rfl⟩
end PositivityTheory.Xgn.LatticeChartPoints
