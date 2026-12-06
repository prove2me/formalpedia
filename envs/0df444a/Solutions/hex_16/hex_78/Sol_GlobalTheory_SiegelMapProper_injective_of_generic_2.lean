-- Prove2me | solution 2 for GlobalTheory.SiegelMapProper.injective_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:38.65215+00:00
-- url     : https://prove2.me/submissions/8b9e8d73-306c-4524-9fa5-0e7be7a8817a

import Mathlib
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPELOfTmap
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverBaseChangeAndFiniteRestrict
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_16.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChangeStatement
import Definitions.hex_4e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumModuliFamilyStatement
import Definitions.hex_a8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuativeLiftGenericPointStatement
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullbackStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_01.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevelExt
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegelMapProper
namespace GlobalTheory.SiegelMapProper
theorem _root_.solution {O K : Type} [CommRing O] [IsDomain O] [Field K] {T : Scheme.{0}} (sT : T ⟶ Sp O)
    [Flat sT] (x : Sp K ⟶ T) (hx : Set.range x ⊆ genericPoints T) (δ : O →+* K) (h : x ≫ sT = spMap δ) :
    Function.Injective δ := by
  let pt : Sp K := (⊥ : PrimeSpectrum K)
  have hs : x pt ∈ genericPoints T := hx ⟨pt, rfl⟩
  obtain ⟨s', hs', e⟩ := Flat.generalizingMap sT (genericPoint_specializes (sT (x pt)))
  have h1 : closure {x pt} ⊆ closure ({s'} : Set T) := specializes_iff_closure_subset.mp hs'
  have h2 := hs.2 isIrreducible_singleton.closure h1
  have h3 : sT (x pt) = genericPoint (Sp O) := by
    rw [← e, (hs'.antisymm (specializes_iff_closure_subset.mpr h2)).eq]
  rw [← Scheme.Hom.comp_apply, h, genericPoint_eq_bot_of_affine] at h3
  rw [RingHom.injective_iff_ker_eq_bot]
  exact congrArg PrimeSpectrum.asIdeal h3
end GlobalTheory.SiegelMapProper
