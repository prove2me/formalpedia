-- Prove2me | solution 1 for GlobalTheory.GenFiniteFibre.eq_genericPoint_of_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:28:00.751919+00:00
-- url     : https://prove2.me/submissions/ccd300ba-043f-4347-bcb1-31eaf5925074

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGeneric
import Theorems.hex_c0.hex_a7.Thm_GlobalTheory_GenFiniteFibre_eq_genericPoint_of_isField
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e4.hex_b0.Thm_GlobalTheory_GenFiniteComp_apply_genericPoint
import Theorems.hex_f3.hex_d6.Thm_GlobalTheory_GenFiniteComp_isField_stalk_apply
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenFiniteFibre
namespace GlobalTheory.GenFiniteFibre
theorem _root_.solution : ∀ (T T' : Scheme.{0}) [IsIntegral T] [IsIntegral T'] (ρ : T' ⟶ T) (d : ℕ), IsGenFinite ρ d → ∀ x : T', ρ x = genericPoint T → x = genericPoint T' := by
  intro T T' _ _ ρ d hρ x hx
  have := hρ.isDominant
  have hη : ρ (genericPoint T') = ρ x :=
    (GlobalTheory.GenFiniteComp.apply_genericPoint ρ).trans hx.symm
  have hsp : genericPoint T' ⤳ x := genericPoint_specializes x
  have hcomm := Scheme.Hom.stalkSpecializes_stalkMap ρ (genericPoint T') x hsp

  have hfin₁ : (ρ.stalkMap (genericPoint T')).hom.Finite := by
    have h := hρ.finrank_eq
    have hA : IsField (T.presheaf.stalk (ρ (genericPoint T'))) :=
      GlobalTheory.GenFiniteComp.isField_stalk_apply ρ
    letI := hA.toField
    letI := (ρ.stalkMap (genericPoint T')).hom.toAlgebra
    exact Module.finite_of_finrank_pos (h ▸ hρ.pos)

  have hbij : Function.Bijective
      (T.presheaf.stalkSpecializes (hsp.map ρ.continuous)).hom :=
    ConcreteCategory.bijective_of_isIso
      (T.presheaf.stalkCongr (Inseparable.of_eq hη.symm)).hom
  have hfin₂ : (T.presheaf.stalkSpecializes (hsp.map ρ.continuous) ≫
      ρ.stalkMap (genericPoint T')).hom.Finite :=
    hfin₁.comp (RingHom.Finite.of_surjective _ hbij.2)
  rw [hcomm] at hfin₂
  have hinj : Function.Injective (T'.presheaf.stalkSpecializes hsp).hom :=
    IsFractionRing.injective (T'.presheaf.stalk x) T'.functionField
  have hint : (ρ.stalkMap x).hom.IsIntegral :=
    RingHom.IsIntegral.tower_bot _ _ hinj hfin₂.to_isIntegral
  have hA : IsField (T.presheaf.stalk (ρ x)) := by
    rw [← hη]; exact GlobalTheory.GenFiniteComp.isField_stalk_apply ρ
  letI := (ρ.stalkMap x).hom.toAlgebra
  haveI : Algebra.IsIntegral (T.presheaf.stalk (ρ x)) (T'.presheaf.stalk x) := ⟨hint⟩
  exact eq_genericPoint_of_isField x (isField_of_isIntegral_of_isField' hA)
end GlobalTheory.GenFiniteFibre
