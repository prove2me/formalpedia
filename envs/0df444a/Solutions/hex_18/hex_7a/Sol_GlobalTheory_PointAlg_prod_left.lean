-- Prove2me | solution 1 for GlobalTheory.PointAlg.prod_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:19:22.059845+00:00
-- url     : https://prove2.me/submissions/7df4bed3-f114-4c1c-ad12-bebdc19e3ad0

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_16.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CountablePointsOfOnto
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_c5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPureVectorsPeriodsSpan
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeSurjectiveOfOntoComplexPoints
import Definitions.hex_20.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldPointOfCountable
import Definitions.hex_f1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldPointOfCmPeriodLattice
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.PointAlg
variable {S S' X : Scheme.{0}} {f : S' ⟶ S} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {φ : G'.left ⟶ G.left}
namespace GlobalTheory.PointAlg
theorem _root_.solution (h : IsGrpPullback G' G f φ) {t' : X ⟶ S'} {t : X ⟶ S} (e : t' ≫ f = t) {n : ℕ}
    (x' : Fin n → (Over.mk t' ⟶ G')) (x : Fin n → (Over.mk t ⟶ G)) (hx : ∀ i, (x' i).left ≫ φ = (x i).left) :
    (List.ofFn x').prod.left ≫ φ = (List.ofFn x).prod.left := by
  subst e
  have h1 := map_list_prod (pushHom h (Over.mk t')) (List.ofFn x')
  rw [List.map_ofFn] at h1
  have h2 : (pushHom h (Over.mk t')) ∘ x' = x := funext fun i => Over.OverMorphism.ext (hx i)
  rw [h2] at h1
  exact congrArg (fun z => z.left) h1
end GlobalTheory.PointAlg
