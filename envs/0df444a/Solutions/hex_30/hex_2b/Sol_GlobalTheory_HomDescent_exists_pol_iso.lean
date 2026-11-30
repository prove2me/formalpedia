-- Prove2me | solution 1 for GlobalTheory.HomDescent.exists_pol_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:40:38.625703+00:00
-- url     : https://prove2.me/submissions/0c467930-2a28-4940-95fe-d7bf57bed90b

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HomDescent
namespace GlobalTheory.HomDescent
theorem _root_.solution (hB : Out.PolBaseChangeSt) {S S' : Scheme.{0}} (t : S' ⟶ S) (P : Out.PolAV S) :
    ∃ (Q : Out.PolAV S') (e : Q.A ≅ (Over.pullback t).obj P.A), IsMonHom e.hom := by
  obtain ⟨Q, g, hg, -, hm, -⟩ := hB S S' t P
  have h : IsGrpPullback Q.A P.A t g := ⟨hg, fun T x y x₀ y₀ hx hy => by
    have ex : x₀ = Out.toBase hg.w x := Over.OverMorphism.ext hx
    have ey : y₀ = Out.toBase hg.w y := Over.OverMorphism.ext hy
    rw [ex, ey, ← hm]; rfl⟩
  obtain ⟨e, he, -⟩ := grpPullback_iso h (isGrpPullback_pullback P.A t)
  exact ⟨Q, e, he⟩
end GlobalTheory.HomDescent
