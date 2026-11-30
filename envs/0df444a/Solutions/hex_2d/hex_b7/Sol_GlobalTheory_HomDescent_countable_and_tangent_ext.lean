-- Prove2me | solution 1 for GlobalTheory.HomDescent.countable_and_tangent_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:10:12.444116+00:00
-- url     : https://prove2.me/submissions/43bbd76d-4d24-4b58-a7cd-d0c9dd92ce34

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_c6.hex_26.Thm_GlobalTheory_HomDescent_pol_countable_and_tangent_ext
import Theorems.hex_72.hex_47.Thm_GlobalTheory_HomDescent_isTangent_comp
import Theorems.hex_30.hex_2b.Thm_GlobalTheory_HomDescent_exists_pol_iso
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_HomLinear_isTangent_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HomDescent
namespace GlobalTheory.HomDescent
theorem _root_.solution (hT : ThetaUnifAV) (hB : Out.PolBaseChangeSt) {S : Scheme.{0}}
    (t : Sp ℂ ⟶ S) (P P' : Out.PolAV S) :
    {f : (Over.pullback t).obj P.A ⟶ (Over.pullback t).obj P'.A | IsMonHom f}.Countable ∧
      ∀ f f' : (Over.pullback t).obj P.A ⟶ (Over.pullback t).obj P'.A, IsMonHom f → IsMonHom f' →
        (∀ v, IsTangent v → v ≫ f = v ≫ f') → f = f' := by
  obtain ⟨Q, e, he⟩ := exists_pol_iso hB t P
  obtain ⟨Q', e', he'⟩ := exists_pol_iso hB t P'
  obtain ⟨h1, h2⟩ := pol_countable_and_tangent_ext hT Q Q'
  constructor
  · refine (h1.image fun g => e.inv ≫ g ≫ e'.hom).mono fun f hf => ?_
    have : IsMonHom f := hf
    exact ⟨e.hom ≫ f ≫ e'.inv, show IsMonHom _ from inferInstance, by simp⟩
  · intro f f' hf hf' h
    have := h2 (e.hom ≫ f ≫ e'.inv) (e.hom ≫ f' ≫ e'.inv) inferInstance inferInstance fun v hv => by
      have := h _ (isTangent_comp e.hom hv)
      simp only [← Category.assoc] at this ⊢
      rw [this]
    simpa using this
end GlobalTheory.HomDescent
