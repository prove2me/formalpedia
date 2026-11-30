-- Prove2me | solution 1 for GlobalTheory.Ex.UnifModel.cExt_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:01:07.637209+00:00
-- url     : https://prove2.me/submissions/bbe675d6-ad76-4716-8bc3-5f7969ff97fc

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_94.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFinsetFactor
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Theorems.hex_54.hex_fb.Thm_GlobalTheory_Ex_UnifModel_isLocalHom_of_integral
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnifModel
namespace GlobalTheory.Ex.UnifModel
theorem _root_.solution {V W : Type} [CommRing V] [IsDomain V] [IsLocalRing V] [CommRing W] [IsDomain W] [IsLocalRing W]
    [Algebra V W] [Algebra.IsIntegral V W] {C : Type} [NormedField C] [IsUltrametricDist C]
    [Algebra (FractionRing V) C] [Algebra (FractionRing W) C] (hV : CExt V (IsLocalRing.maximalIdeal V) C)
    (h : ∀ x, algebraMap (FractionRing W) C (algebraMap W _ (algebraMap V W x)) =
      algebraMap (FractionRing V) C (algebraMap V _ x)) : CExt W (IsLocalRing.maximalIdeal W) C := by
  let v := NormedField.valuation (K := C)
  have hv : ∀ x : C, x ∈ v.valuationSubring ↔ ‖x‖ ≤ 1 := fun x => by
    rw [Valuation.mem_valuationSubring_iff]; exact NNReal.coe_le_coe.symm
  let g : W →+* C := (algebraMap (FractionRing W) C).comp (algebraMap W _)
  let g₀ : V →+* v.valuationSubring := (g.comp (algebraMap V W)).codRestrict _ fun x => (hv _).2 (by
    rw [RingHom.comp_apply, RingHom.comp_apply, h]; exact hV.1 x)
  have hg : ∀ x, g x ∈ v.valuationSubring := fun x => by
    have : IsIntegral v.valuationSubring (g x) :=
      IsIntegral.map_of_comp_eq g₀ g rfl (Algebra.IsIntegral.isIntegral (R := V) x)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
    exact hy ▸ y.2
  have hm : ∀ x : v.valuationSubring, x ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ ‖(x : C)‖ < 1 := fun x => by
    rw [Valuation.mem_maximalIdeal_iff]; exact NNReal.coe_lt_coe.symm
  have hl := isLocalHom_of_integral (V := V) (g.codRestrict _ hg) fun x hx => (hm _).2 (by
    show ‖algebraMap (FractionRing W) C (algebraMap W _ (algebraMap V W x))‖ < 1
    rw [h]; exact hV.2 x hx)
  exact ⟨fun r => (hv _).1 (hg r), fun r hr => (hm _).1 (map_nonunit (g.codRestrict _ hg) r hr)⟩
end GlobalTheory.Ex.UnifModel
