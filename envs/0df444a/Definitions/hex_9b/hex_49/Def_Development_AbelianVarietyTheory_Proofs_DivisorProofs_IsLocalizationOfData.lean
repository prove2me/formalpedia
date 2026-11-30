-- Prove2me | Definitions.hex_9b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationOfData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationOfData
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-24T16:18:00.845939+00:00
-- url     : https://prove2.me/theorems/9b49dfac-39ce-4a48-a57b-92ca895646d3
-- title:
--   Is Localization Of Data
-- statement:
--   Definitions and structural lemmas for Is Localization Of Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalizationOfData.lean

import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingH1InvertingMorphisms
import Definitions.hex_ce.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueCommaOfBasis
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocOAff
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_98.hex_44.Thm_GlobalTheory_CechDR_oneFormsMapOfFunctorMorphism_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.CechDR
namespace GlobalTheory.CechDR.FormExt
attribute [local instance] GlobalTheory.Cris.opModule GlobalTheory.Cris.isCentralScalar_kaehler GlobalTheory.Cris.isScalarTower_kaehler
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
def extMap {T T' : C} (φ : T ⟶ T') :
    TrivSqZeroExt (F.obj T) Ω[F.obj T⁄R] →ₐ[R] TrivSqZeroExt (F.obj T') Ω[F.obj T'⁄R] :=
  { semiDiag (semiHom_mp F φ) with
    commutes' := fun r ↦ by
      change semiDiag (semiHom_mp F φ) (algebraMap R _ r) = algebraMap R _ r
      ext
      · rw [fst_semiDiag]; simp [TrivSqZeroExt.algebraMap_eq_inl', (semiHom_mp F φ).map_algebraMap]
      · rw [snd_semiDiag]; simp [TrivSqZeroExt.algebraMap_eq_inl'] }
theorem fst_extMap {T T' : C} (φ : T ⟶ T') (c : TrivSqZeroExt (F.obj T) Ω[F.obj T⁄R]) :
    (extMap F φ c).fst = mp F φ c.fst := fst_semiDiag _ c
theorem snd_extMap {T T' : C} (φ : T ⟶ T') (c : TrivSqZeroExt (F.obj T) Ω[F.obj T⁄R]) :
    (extMap F φ c).snd = p1 F φ c.snd := snd_semiDiag _ c
def omExt : C ⥤ CommAlgCat.{0} R where
  obj T := CommAlgCat.of R (TrivSqZeroExt (F.obj T) Ω[F.obj T⁄R])
  map φ := CommAlgCat.ofHom (extMap F φ)
  map_id T := CommAlgCat.hom_ext (AlgHom.ext fun c ↦ TrivSqZeroExt.ext
    ((fst_extMap F _ c).trans (mp_id F T _)) ((snd_extMap F _ c).trans (oneFormsMapOfFunctorMorphism_id F _)))
  map_comp φ ψ := CommAlgCat.hom_ext (AlgHom.ext fun c ↦ TrivSqZeroExt.ext
    ((fst_extMap F _ c).trans ((mp_comp F φ ψ _).trans (by
      change _ = ((extMap F ψ) (extMap F φ c)).fst
      rw [fst_extMap, fst_extMap])))
    ((snd_extMap F _ c).trans ((oneFormsMapOfFunctorMorphism_comp F φ ψ _).trans (by
      change _ = ((extMap F ψ) (extMap F φ c)).snd
      rw [snd_extMap, snd_extMap]))))
end GlobalTheory.CechDR.FormExt
namespace GlobalTheory.CechDR.FormExt
attribute [local instance] GlobalTheory.Cris.opModule GlobalTheory.Cris.isCentralScalar_kaehler GlobalTheory.Cris.isScalarTower_kaehler
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
end GlobalTheory.CechDR.FormExt
namespace GlobalTheory.CechDR.FormExt
attribute [local instance] GlobalTheory.Cris.opModule GlobalTheory.Cris.isCentralScalar_kaehler GlobalTheory.Cris.isScalarTower_kaehler
end GlobalTheory.CechDR.FormExt


