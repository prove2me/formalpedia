-- Prove2me | solution 1 for GlobalTheory.TanForms.back_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:57:17.036033+00:00
-- url     : https://prove2.me/submissions/54ddf77c-e7df-4bb8-a325-53697d0de4ef

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_f9.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueRingHomOfSqZeroExtPointAffineStatement
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationSqZeroPointsUnitToPointStatement
import Definitions.hex_0e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalOneFormsIsBaseChangeTangentRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh GlobalTheory.AbTan
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TanForms
variable {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A]
variable (U : A.left.affineOpens) {M : Type} [AddCommGroup M] [Module (Sec A.hom U.1) M]
  [Module (Sec A.hom U.1)ᵐᵒᵖ M] [IsCentralScalar (Sec A.hom U.1) M] [Module R M] [IsScalarTower R (Sec A.hom U.1) M]
variable (τ : TrTy A)
variable {A τ}
namespace GlobalTheory.TanForms
theorem _root_.solution (hb : TrBij A τ) (y : Sp (TrivSqZeroExt (Sec A.hom U.1) M) ⟶ A.left)
    (hy : Lifts A.hom (affPt A.hom U) y) :
    Lifts A.hom (unitPt A (Sec A.hom U.1)) (back A U τ y) ∧ τ (Sec A.hom U.1) M (affPt A.hom U) (back A U τ y) = y := by
  haveI : Nonempty (Sp (TrivSqZeroExt (Sec A.hom U.1) M) ⟶ A.left) := ⟨y⟩
  have h := (hb (Sec A.hom U.1) M (affPt A.hom U) (affPt_w A.hom U)).surjOn hy
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
end GlobalTheory.TanForms
