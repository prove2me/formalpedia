-- Prove2me | solution 1 for P2M_GlobalTheory_PrimNorm_diff__quadratic_456830c5cb30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:58:45.077682+00:00
-- url     : https://prove2.me/submissions/756105bd-86bc-47dd-a5ee-5835e00ca65c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Theorems.hex_2b.hex_f1.Thm_P2M_GlobalTheory_PrimNorm_diff__mul_left_eq_b2649915f5e9
import Theorems.hex_e6.hex_46.Thm_P2M_GlobalTheory_PrimNorm_diff__mul_left_de1fac0ae622
import Theorems.hex_5b.hex_51.Thm_P2M_GlobalTheory_PrimNorm_diff__quadratic_0ff6f7f6382a
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNorm
open GlobalTheory.MulPull
variable {A U : Type} [CommGroup A] [CommGroup U]
variable {m : A → U}
variable (hc : ∀ x y z, diff₃ m x y z = 1)
include hc
namespace GlobalTheory.PrimNorm
theorem _root_.solution (w w' : A →* A) (hw : ∀ y, w y * w' y = y)
    (ha : ∀ x y, diff₂ m (w x) y = diff₂ m x (w' y)) (x y z : A) :
    diff₃ (fun x => diff₂ m x (w x)) x y z = 1 := by
  have e := diff₂_mul_left_eq (m := fun x => diff₂ m x (w x)) x y z
  rw [diff₂_quadratic hc w w' hw ha, diff₂_quadratic hc w w' hw ha, diff₂_quadratic hc w w' hw ha,
    diff₂_mul_left hc] at e
  exact mul_eq_right.1 e.symm
end GlobalTheory.PrimNorm
