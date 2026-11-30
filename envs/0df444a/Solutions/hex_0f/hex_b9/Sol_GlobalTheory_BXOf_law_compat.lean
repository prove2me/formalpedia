-- Prove2me | solution 1 for GlobalTheory.BXOf.law_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:16:50.551614+00:00
-- url     : https://prove2.me/submissions/7bf3860d-b856-49ab-b206-207e3e7d859d

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Theorems.hex_82.hex_e0.Thm_GlobalTheory_BXOf_val_pull3
import Theorems.hex_3c.hex_f9.Thm_GlobalTheory_BXOf_lift_four_points_comp_projections
import Theorems.hex_eb.hex_55.Thm_GlobalTheory_BXOf_comp_padd
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.BXOf
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {S₀ : Scheme.{0}} {G : Over S₀} [GrpObj G] [IsCommMonObj G] {P : LB (G ⊗ G).left} (β : IsBiext G P)
  {T : Over S₀} {z : T.left} {J : (T.left ⟶ (G ⊗ G).left) → P.ι}
namespace GlobalTheory.BXOf
theorem _root_.solution (hJ : Good P z J) (x x' y y' : T ⟶ G) :
    val β.law1 (lift x (lift x' (y * y'))).left z J * val β.law2 (lift x (lift y y')).left z J *
        val β.law2 (lift x' (lift y y')).left z J =
      val β.law2 (lift (x * x') (lift y y')).left z J * val β.law1 (lift x (lift x' y)).left z J *
        val β.law1 (lift x (lift x' y')).left z J := by
  have := val_corr hJ β.compat (lift x (lift x' (lift y y'))).left
  have e := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans
      (congrArg₂ (· * ·) (val_pull3 _ hJ _ _ _ _) (val_pull3 _ hJ _ _ _ _))) (val_pull3 _ hJ _ _ _ _))).symm.trans
    (this.trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans
      (congrArg₂ (· * ·) (val_pull3 _ hJ _ _ _ _) (val_pull3 _ hJ _ _ _ _))) (val_pull3 _ hJ _ _ _ _))))
  obtain ⟨a₀, a₁, a₂, a₃⟩ := lift_four_points_comp_projections x x' y y'
  rwa [comp_padd, comp_padd, a₀, a₁, a₂, a₃] at e
end GlobalTheory.BXOf
