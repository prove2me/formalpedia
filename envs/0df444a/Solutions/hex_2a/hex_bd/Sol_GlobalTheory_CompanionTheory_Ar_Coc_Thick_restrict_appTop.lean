-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Thick.restrict_appTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:22:34.507559+00:00
-- url     : https://prove2.me/submissions/433ca594-768c-4c70-946d-8bbd5907c86b

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick
namespace GlobalTheory.CompanionTheory.Ar.Coc.Thick
theorem _root_.solution {Y Z : Scheme.{0}} (f : Y ⟶ Z) (U : Z.Opens) (a : Γ(U.toScheme, ⊤)) :
    (f ⁻¹ᵁ U).topIso.hom.hom ((f ∣_ U).appTop.hom a) = (f.app U).hom (U.topIso.hom.hom a) := by
  have h0 : (f.app (U.ι ''ᵁ ⊤) ≫ Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op) ≫
      Y.presheaf.map (eqToHom (f ⁻¹ᵁ U).ι_image_top.symm).op =
      Z.presheaf.map (eqToHom U.ι_image_top.symm).op ≫ f.app U := by
    rw [f.naturality (eqToHom U.ι_image_top.symm).op, Category.assoc]
    exact congrArg (f.app _ ≫ ·) ((Y.presheaf.map_comp (eqToHom (image_morphismRestrict_preimage f U ⊤)).op
      (eqToHom (f ⁻¹ᵁ U).ι_image_top.symm).op).symm.trans (congrArg _ (Subsingleton.elim _ _)))
  have h : (f ∣_ U).appTop ≫ (f ⁻¹ᵁ U).topIso.hom = U.topIso.hom ≫ f.app U := by
    rw [morphismRestrict_appTop]
    exact h0
  exact congrArg (fun q => q.hom a) h
end GlobalTheory.CompanionTheory.Ar.Coc.Thick
