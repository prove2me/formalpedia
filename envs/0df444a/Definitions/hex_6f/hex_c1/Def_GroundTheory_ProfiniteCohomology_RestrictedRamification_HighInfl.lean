-- Prove2me | Definitions.hex_6f.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighInfl
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_HighInfl
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:48:28.26244+00:00
-- url     : https://prove2.me/theorems/6fc1574a-f8d9-532c-a019-4c88d7b2e980
-- title:
--   High Infl
-- statement:
--   Definitions and structural lemmas for High Infl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighInfl.lean

import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_f5.hex_d4.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_one_galUnits
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_33.hex_0b.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__5de6903b6f2d
import Theorems.hex_cd.hex_78.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__bae5173fa4e3
import Theorems.hex_f7.hex_89.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__fb61531df879
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Mathlib
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
section Groups
variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
def IsIsoModCoprime (ℓ : ℕ) (f : X →+ Y) : Prop :=
  (∀ x, f x = 0 → ∃ m : ℕ, m.Coprime ℓ ∧ m • x = 0) ∧ ∀ y, ∃ m : ℕ, m.Coprime ℓ ∧ ∃ x, f x = m • y
namespace IsIsoModCoprime
variable {ℓ : ℕ}
theorem comp {g : Y →+ Z} {f : X →+ Y} (hg : IsIsoModCoprime ℓ g) (hf : IsIsoModCoprime ℓ f) :
    IsIsoModCoprime ℓ (g.comp f) := by
  refine ⟨fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨m, hm, hmx⟩ := hg.1 (f x) hx
    obtain ⟨m', hm', hm'x⟩ := hf.1 (m • x) (by rw [map_nsmul, hmx])
    exact ⟨m' * m, Nat.Coprime.mul_left hm' hm, by rw [mul_smul]; exact hm'x⟩
  · obtain ⟨m, hm, y, hy⟩ := hg.2 z
    obtain ⟨m', hm', x, hx⟩ := hf.2 y
    exact ⟨m' * m, Nat.Coprime.mul_left hm' hm, x, by
      rw [AddMonoidHom.comp_apply, hx, map_nsmul, hy, ← mul_smul]⟩
end IsIsoModCoprime
end Groups
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
omit [TopologicalSpace G] [IsTopologicalGroup G] in

theorem range_repHom_le_comap {A B : Rep.{u} k G} (f : A ⟶ B) (g : G) :
    LinearMap.range f.hom.toLinearMap ≤ (LinearMap.range f.hom.toLinearMap).comap (B.ρ g) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨A.ρ g a, Rep.hom_comm_apply f g a⟩
section Torsion
variable [CompactSpace G]
end Torsion
section ShortExact
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃]
end ShortExact
section Injective
variable [CompactSpace G] {X Y : Rep.{u} k G} [IsDiscreteRep X] [IsDiscreteRep Y]
end Injective
section Shift
variable [CompactSpace G] (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
noncomputable abbrev coindInvariants : ShortComplex (Rep.{u} k (G ⧸ N)) :=
  (coindShortComplex A).map (Rep.quotientToInvariantsFunctor k N)
noncomputable def coindInvQuotShortComplex : ShortComplex (Rep.{u} k (G ⧸ N)) :=
  ShortComplex.mk (coindInvariants A N).f
    (Rep.mkQ _ (LinearMap.range (coindInvariants A N).f.hom.toLinearMap) (range_repHom_le_comap _)) (by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)
instance isDiscreteRep_coindInvQuotShortComplex_X₁ : IsDiscreteRep (coindInvQuotShortComplex A N).X₁ :=
  isDiscreteRep_quotientToInvariants_of_normal A N
instance isDiscreteRep_coindInvQuotShortComplex_X₂ : IsDiscreteRep (coindInvQuotShortComplex A N).X₂ :=
  isDiscreteRep_quotientToInvariants_of_normal (discreteCoind k G A) N
instance isDiscreteRep_coindInvQuotShortComplex_X₃ : IsDiscreteRep (coindInvQuotShortComplex A N).X₃ :=
  isDiscreteRep_quotient _ _ _
omit [CompactSpace G] in

theorem coindInvQuotShortComplex_shortExact : (coindInvQuotShortComplex A N).ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat.{u} k)),
      ShortComplex.moduleCat_exact_iff]
    intro y hy
    change Submodule.Quotient.mk (p := LinearMap.range (coindInvariants A N).f.hom.toLinearMap) y = 0 at hy
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
    exact ⟨x, hx⟩
  mono_f := (Rep.mono_iff_injective _).2 fun x y h =>
    Subtype.ext (coindEmbedding_injective A (congrArg Subtype.val h))
  epi_g := (Rep.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
noncomputable def coindInvQuotToInvariants :
    (coindInvQuotShortComplex A N).X₃ ⟶ (coindInvariants A N).X₃ :=
  Rep.ofHom ⟨(LinearMap.range (coindInvariants A N).f.hom.toLinearMap).liftQ
      (coindInvariants A N).g.hom.toLinearMap (by
        rintro _ ⟨x, rfl⟩
        exact congrArg (fun φ => φ.hom x) (coindInvariants A N).zero), fun g =>
    Submodule.linearMap_qext _ (LinearMap.ext fun x => Rep.hom_comm_apply (coindInvariants A N).g g x)⟩
noncomputable def coindInvQuotToSelf :
    (coindInvQuotShortComplex A N).map (Rep.resFunctor (QuotientGroup.mk' N)) ⟶ coindShortComplex A where
  τ₁ := Rep.ofHom (A.ρ.quotientToInvariants_lift N)
  τ₂ := Rep.ofHom ((discreteCoind k G A).ρ.quotientToInvariants_lift N)
  τ₃ := (Rep.resFunctor (QuotientGroup.mk' N)).map (coindInvQuotToInvariants A N) ≫
    Rep.ofHom ((coindCokernel A).ρ.quotientToInvariants_lift N)
  comm₁₂ := rfl
  comm₂₃ := by
    ext x
    rfl
variable [TotallyDisconnectedSpace G] {A N}
end Shift
end GroundTheory.ProfCoh


