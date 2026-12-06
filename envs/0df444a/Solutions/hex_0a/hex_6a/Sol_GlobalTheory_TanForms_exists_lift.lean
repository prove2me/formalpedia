-- Prove2me | solution 1 for GlobalTheory.TanForms.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:05:41.244391+00:00
-- url     : https://prove2.me/submissions/9f6bd3b0-1ef6-4887-b5a8-8478fc0d50fd

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_f9.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueRingHomOfSqZeroExtPointAffineStatement
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationSqZeroPointsUnitToPointStatement
import Definitions.hex_0e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalOneFormsIsBaseChangeTangentRep
import Theorems.hex_14.hex_dd.Thm_GlobalTheory_TanForms_lifts_pt
import Theorems.hex_96.hex_33.Thm_GlobalTheory_TanForms_back_eq
import Theorems.hex_b2.hex_86.Thm_GlobalTheory_TanForms_key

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
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {W : Type} [AddCommGroup W] [Module R W]
variable (tr : TanRep A W) {τ : TrTy A} (hb : TrBij A τ) (hn : TrNat A τ) (U : A.left.affineOpens)
  {M : Type} [AddCommGroup M] [Module (Sec A.hom U.1) M] [Module (Sec A.hom U.1)ᵐᵒᵖ M]
  [IsCentralScalar (Sec A.hom U.1) M] [Module R M] [IsScalarTower R (Sec A.hom U.1) M]
include hb hn
namespace GlobalTheory.TanForms
theorem _root_.solution (g : W →ₗ[R] M) :
    ∃ ψ : Ω[Sec A.hom U.1⁄R] →ₗ[Sec A.hom U.1] M, (ψ.restrictScalars R) ∘ₗ eU tr τ U = g := by
  obtain ⟨z, ⟨hz, hzg⟩, -⟩ := tr.bij (B := Sec A.hom U.1) (M := M) g
  have hy := (hb (Sec A.hom U.1) M (affPt A.hom U) (affPt_w A.hom U)).mapsTo hz
  obtain ⟨d, hd⟩ := lifts_pt A U _ hy
  refine ⟨d.liftKaehlerDifferential, ?_⟩
  rw [← key tr hb hn U, Derivation.liftKaehlerDifferential_comp, hd, back_eq U hb z hz _ rfl, hzg]
end GlobalTheory.TanForms
