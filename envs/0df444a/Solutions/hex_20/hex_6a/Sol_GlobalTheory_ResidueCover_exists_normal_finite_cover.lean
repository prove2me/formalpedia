-- Prove2me | solution 1 for GlobalTheory.ResidueCover.exists_normal_finite_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:21:19.115574+00:00
-- url     : https://prove2.me/submissions/6d3aceea-f82c-4e85-81d1-04854e97ef38

import Mathlib
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_1b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalCoverResiduePoint
import Theorems.hex_83.hex_86.Thm_GlobalTheory_ResidueCover_isPreimmersion_toNormalization
import Theorems.hex_b5.hex_36.Thm_GlobalTheory_IsGenericPointHom_of_isPreimmersion
import Theorems.hex_4d.hex_d8.Thm_GlobalTheory_IsNormalScheme_normalization_of_isIntegral
import Theorems.hex_d8.hex_9e.Thm_GlobalTheory_isFinite_fromNormalization_SpecMap_fromSpecStalk
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResidueCover
namespace GlobalTheory.ResidueCover
theorem _root_.solution : ∀ (F : Type) [Field F] [CharZero F] (Y : Scheme.{0}) (p : Y ⟶ Sp F) [LocallyOfFiniteType p] [QuasiCompact p] (y₀ : Y) (k' : Type) [Field k'] [Algebra (Y.residueField y₀) k'] [FiniteDimensional (Y.residueField y₀) k'], ∃ (W : Scheme.{0}) (_ : IsIntegral W) (π : W ⟶ Y) (j : Sp k' ⟶ W), IsFinite π ∧ AlgebraicGeometry.IsNoetherian W ∧ ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme W ∧ GlobalTheory.IsGenericPointHom j ∧ j ≫ π = spMap (algebraMap (Y.residueField y₀) k') ≫ Y.fromSpecResidueField y₀ := by
  intro F _ _ Y p _ _ y₀ k' _ _ _
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  haveI : CharZero (Y.residueField y₀) := charZero_of_injective_ringHom
    ((Scheme.ΓSpecIso (.of F)).inv ≫ p.appTop ≫ Y.Γevaluation y₀).hom.injective
  haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap (Y.residueField y₀) k').injective
  let φ : Y.presheaf.stalk y₀ ⟶ .of k' :=
    Y.residue y₀ ≫ CommRingCat.ofHom (algebraMap (Y.residueField y₀) k')
  have hφ : φ.hom.EssFiniteType :=
    .comp (RingHom.FiniteType.of_surjective _ (Y.residue_surjective y₀)).essFiniteType
      (RingHom.finite_algebraMap.mpr inferInstance).finiteType.essFiniteType
  let g : Spec (.of k') ⟶ Y := Spec.map φ ≫ Y.fromSpecStalk y₀
  haveI hfin : IsFinite g.fromNormalization :=
    GlobalTheory.isFinite_fromNormalization_SpecMap_fromSpecStalk p y₀ φ hφ
  haveI := isPreimmersion_toNormalization y₀ g rfl
  haveI := GlobalTheory.IsNormalScheme.normalization_of_isIntegral g
  haveI : IsLocallyNoetherian g.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian g.fromNormalization
  haveI : CompactSpace g.normalization :=
    QuasiCompact.compactSpace_of_compactSpace g.fromNormalization
  refine ⟨g.normalization, inferInstance, g.fromNormalization, g.toNormalization, hfin, {},
    GlobalTheory.IsNormalScheme.pred _, .of_isPreimmersion _, ?_⟩
  rw [g.toNormalization_fromNormalization]
  exact ((Spec.map_comp _ _) =≫ _).trans (Category.assoc _ _ _)
end GlobalTheory.ResidueCover
