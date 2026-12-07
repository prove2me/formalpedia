-- Prove2me | solution 2 for GlobalTheory.objMap_unique_of_isDominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:56:13.301158+00:00
-- url     : https://prove2.me/submissions/138aa92a-736d-4f11-b6e0-0b13beffa699

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Theorems.hex_51.hex_9e.Thm_GlobalTheory_ObjRigid_aut_eq_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6e.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabMap_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
namespace GlobalTheory
theorem _root_.solution (hS : Out.SerreSt) {B B' : Type} [CommRing B] [CommRing B'] {b : Base l B}
    {b' : Base l B'} {S S' : Scheme.{0}} [IsLocallyNoetherian S'] {s : S ⟶ Sp B} {s' : S' ⟶ Sp B'}
    {k : Type} [Field k] [IsAlgClosed k] (x : Sp k ⟶ S') [IsDominant x]
    {o : Obj D l b s} {o₁ : Obj D l b' s'} {y : S' ⟶ S} (m m' : ObjMap o₁ o y) :
    m.toSABMap.φ = m'.toSABMap.φ := by
  obtain ⟨θ, hθ, hφ, hact, -, w, hw, -⟩ := sabMap_iso m.toSABMap m'.toSABMap rfl rfl
  have h := ObjRigid.aut_eq_id hS o₁ x θ hact ⟨w, hw⟩ fun a => by
    apply Over.OverMorphism.ext
    apply m'.cart.1.hom_ext
    · rw [Over.comp_left, Category.assoc]
      exact (congrArg _ hφ).trans ((m.eta a).trans (m'.eta a).symm)
    · rw [Over.w, Over.w]
  rw [← hφ, h, Over.id_left, Category.id_comp]
end GlobalTheory
