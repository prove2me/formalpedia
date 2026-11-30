-- Prove2me | solution 1 for GlobalTheory.PrimSec.app_injective_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:46:19.196355+00:00
-- url     : https://prove2.me/submissions/0b31a88b-e15f-46a2-ba76-214b68784d92

import Mathlib
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingExistsAssociatedOfSumEqZero
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Theorems.hex_72.hex_12.Thm_GlobalTheory_PrimSec_cst_smooth
import Theorems.hex_43.hex_b6.Thm_GlobalTheory_PrimSec_isLocalization_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PrimSec
variable {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {X XK : Scheme.{0}} {f : X ⟶ Sp O} {j : XK ⟶ X} {fK : XK ⟶ Sp K}
  (H : IsPullback j fK f (spMap (algebraMap O K)))
include H
namespace GlobalTheory.PrimSec
theorem _root_.solution [Smooth f] {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Injective (j.app U).hom := by
  letI := (j.app U).hom.toAlgebra
  haveI := isLocalization_app H hU
  letI := (AbLaw.cst f U).toAlgebra
  haveI : Module.Flat O Γ(X, U) := (cst_smooth f hU).flat
  refine IsLocalization.injective (M := (nonZeroDivisors O).map (AbLaw.cst f U)) Γ(XK, j ⁻¹ᵁ U) ?_
  rintro _ ⟨π, hπ, rfl⟩
  have := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, U)) hπ
  refine mem_nonZeroDivisors_iff_left.2 fun b hb => this ?_
  simp only [Algebra.smul_def, mul_zero]
  exact hb
end GlobalTheory.PrimSec
