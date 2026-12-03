-- Prove2me | Definitions.hex_c3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionLiftAbelianPartFiniteExtension
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionLiftAbelianPartFiniteExtension
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:46:11.588913+00:00
-- url     : https://prove2.me/theorems/c365bc91-3b9f-5d24-aa55-9f914e8a6a65
-- title:
--   Torsion Lift Abelian Part Finite Extension
-- statement:
--   Definitions and structural lemmas for Torsion Lift Abelian Part Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorsionLiftAbelianPartFiniteExtension.lean

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_7c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionGeometricPointOfField
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OverPointsExtOfInjective
import Definitions.hex_42.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinsetPointExtendsValuationSubalgebra
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartImageEqOneIffTorusPoint
import Definitions.hex_b1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartImageOneMulInv
import Definitions.hex_51.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLiftExtending
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFormalTorusPointsSemiAbelianModel
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.TorsionLift
section
variable {V : Type} [CommRing V]
abbrev PT (V W : Type) [CommRing V] [CommRing W] [Algebra V W] : Over (Spec (CommRingCat.of V)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap V W)))
def ptMap {W W' : Type} [CommRing W] [CommRing W'] [Algebra V W] [Algebra V W'] (ψ : W →ₐ[V] W') :
    PT V W' ⟶ PT V W :=
  Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ψ.comp_algebraMap)
end
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] {s : HidaSetting V A G}
def Im (t : Tower s) (a : t.Alg) (W : Type) [CommRing W] [Algebra V W] (x : PT V W ⟶ G) (b : PT V W ⟶ a.B) : Prop :=
  ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of W)) (xe : Z ⟶ (thickObj V (IsLocalRing.maximalIdeal V) e G).left), xe ≫ (fstG _ e G).left = r ≫ (x).left → xe ≫ (t.l e).Q.q.left ≫ a.b e = r ≫ (b).left
def Tp (t : Tower s) (W : Type) [CommRing W] [Algebra V W] (x : PT V W ⟶ G) (c : Multiplicative s.X →* Wˣ) : Prop :=
  ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of W)) (τ : Z ⟶ (splitTorus _ s.X).left), τ ≫ (splitTorus (Spec (CommRingCat.of (V ⧸ (IsLocalRing.maximalIdeal V) ^ (e + 1)))) s.X).hom ≫ thick V _ e = r ≫ (Spec.map (CommRingCat.ofHom (algebraMap V W))) → (∀ χ, τ.appTop.hom (charUnit _ s.X χ).val = scal r (c (Multiplicative.ofAdd χ)).val) → τ ≫ (t.l e).Q.i.left ≫ (fstG _ e G).left = r ≫ (x).left
end GlobalTheory.TorsionLift
end


