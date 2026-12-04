-- Prove2me | solution 1 for GlobalTheory.TorsionLift.correct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:22:23.111004+00:00
-- url     : https://prove2.me/submissions/3448677f-ba21-4434-9cde-8feaec62162f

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
import Definitions.hex_c3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionLiftAbelianPartFiniteExtension
import Theorems.hex_90.hex_f2.Thm_GlobalTheory_UU_exists_formalTorus_points
import Theorems.hex_9e.hex_09.Thm_GlobalTheory_UU_image_eq_one_iff_torus_point
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_UU_image_one_mul_inv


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
open GlobalTheory GlobalTheory.TorsionLift
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] {s : HidaSetting V A G}
namespace GlobalTheory.TorsionLift
theorem _root_.solution {t : Tower s} {a : t.Alg} {W : Type} [CommRing W] [IsLocalRing W] [Algebra V W]
    (hc : IsAdicComplete ((IsLocalRing.maximalIdeal V).map (algebraMap V W)) W) (hl : IsLocalHom (algebraMap V W))
    {x : PT V W ⟶ G} {b : PT V W ⟶ a.B} (h : Im t a W x b) (N : ℕ) (d : Multiplicative s.X →* Wˣ)
    (hd : Tp t W (x ^ N) (d ^ N)) : ∃ y : PT V W ⟶ G, y ^ N = 1 ∧ Im t a W y b := by
  obtain ⟨κ, -, hk⟩ := GlobalTheory.UU.exists_formalTorus_points V A G s t W hc hl
  have h1 : x ^ N = κ (d ^ N) := (hk _ _).2 hd
  have h2 : Im t a W (κ d) 1 :=
    (GlobalTheory.UU.image_eq_one_iff_torus_point V A G s t a W hc hl (κ d)).2 ⟨d, (hk _ _).1 rfl⟩
  have h3 : Im t a W (κ d)⁻¹ 1⁻¹ := ((GlobalTheory.UU.image_one_mul_inv V A G s t a W _ _ _ _).2 h2 h2).2
  have h4 : Im t a W (x * (κ d)⁻¹) (b * 1⁻¹) := ((GlobalTheory.UU.image_one_mul_inv V A G s t a W _ _ _ _).2 h h3).1
  rw [inv_one, _root_.mul_one] at h4
  refine ⟨_, ?_, h4⟩
  rw [mul_pow, h1, inv_pow, map_pow, mul_inv_cancel]
end GlobalTheory.TorsionLift
