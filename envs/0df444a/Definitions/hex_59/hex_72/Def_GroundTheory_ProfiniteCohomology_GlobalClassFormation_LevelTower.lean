-- Prove2me | Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:18:11.103887+00:00
-- url     : https://prove2.me/theorems/5972f2bb-63f0-533a-90aa-4686d60bb996
-- title:
--   Level Tower
-- statement:
--   Definitions and structural lemmas for Level Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelTower.lean

import Mathlib
import Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Theorems.hex_8e.hex_d1.Thm_GroundTheory_Global_forall_smul_eq_iff_mem_range_ideleClassMap
import Theorems.hex_3a.hex_3b.Thm_GroundTheory_Global_ideleClassMap_injective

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
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module IntermediateField
section Tower
variable (K F M : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Field M]
  [NumberField M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
omit [NumberField K] in

theorem smul_ideleClassMap_restrictNormal [Normal K F] (σ : Gal(M/K)) (c : IdeleClassGroup F) :
    σ • ideleClassMap F M c = ideleClassMap F M (AlgEquiv.restrictNormalHom F σ • c) :=
  ideleClassEquiv_ideleClassMap_of_comm (AlgEquiv.restrictNormalHom F σ : F ≃+* F) (σ : M ≃+* M)
    (fun l => (AlgEquiv.restrictNormal_commutes σ F l).symm) c
variable [Normal K F] [IsGalois K M]
noncomputable def classFixingCohomologyIso (n : ℕ) :
    groupCohomology (ideleClassRep F M) n ≅
      groupCohomology (Rep.res (galFixing K F M).subtype (ideleClassRep K M)) n :=
  groupCohomology.mapIso (galFixingEquiv K F M) (LinearEquiv.refl _ _)
    (fun _ => LinearMap.ext fun _ => rfl) n
omit [NumberField K] [IsGalois K M] in

theorem smul_ideleClassMap_of_mem_galFixing (g : galFixing K F M) (c : IdeleClassGroup F) :
    (g : Gal(M/K)) • ideleClassMap F M c = ideleClassMap F M c := by
  rw [smul_ideleClassMap_restrictNormal, MonoidHom.mem_ker.1 g.2, one_smul]
noncomputable def classToInvariants :
    (ideleClassRep K F) →ₗ[ℤ]
      Representation.invariants ((ideleClassRep K M).ρ.comp (galFixing K F M).subtype) :=
  LinearMap.codRestrict _
    ((MonoidHom.toAdditive (ideleClassMap F M)).toIntLinearMap :
      (ideleClassRep K F) →ₗ[ℤ] (ideleClassRep K M)) fun x g =>
    congrArg Additive.ofMul
      (smul_ideleClassMap_of_mem_galFixing K F M g (Additive.toMul (α := IdeleClassGroup F) x))
omit [NumberField K] in

theorem classToInvariants_bijective : Function.Bijective (classToInvariants K F M) := by
  have : IsGalois F M := IsGalois.tower_top_of_isGalois K F M
  constructor
  · intro x y h
    have h' : ideleClassMap F M (Additive.toMul (α := IdeleClassGroup F) x) =
        ideleClassMap F M (Additive.toMul (α := IdeleClassGroup F) y) :=
      congrArg (fun v => Additive.toMul (α := IdeleClassGroup M) v.1) h
    exact Additive.toMul.injective (ideleClassMap_injective h')
  · intro v
    have hfix : ∀ τ : Gal(M/F), τ • Additive.toMul (α := IdeleClassGroup M) v.1 =
        Additive.toMul (α := IdeleClassGroup M) v.1 := by
      intro τ
      have := v.2 ⟨galRestrictScalars K F M τ, (range_galRestrictScalars K F M) ▸ ⟨τ, rfl⟩⟩
      exact congrArg (Additive.toMul (α := IdeleClassGroup M)) this
    obtain ⟨c, hc⟩ := (forall_smul_eq_iff_mem_range_ideleClassMap
      (Additive.toMul (α := IdeleClassGroup M) v.1)).1 hfix
    exact ⟨Additive.ofMul c, Subtype.ext (congrArg Additive.ofMul hc)⟩
noncomputable def classInvariantsEquiv :
    (ideleClassRep K F) ≃ₗ[ℤ]
      Representation.invariants ((ideleClassRep K M).ρ.comp (galFixing K F M).subtype) :=
  LinearEquiv.ofBijective _ (classToInvariants_bijective K F M)
noncomputable def classQuotientCohomologyIso (n : ℕ) :
    groupCohomology (ideleClassRep K F) n ≅
      groupCohomology ((ideleClassRep K M).quotientToInvariants (galFixing K F M)) n :=
  groupCohomology.mapIso (galQuotientEquiv K F M).symm (classInvariantsEquiv K F M) (fun g => by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) M g
    have hq : (galQuotientEquiv K F M).symm (AlgEquiv.restrictNormalHom F σ) =
        (σ : Gal(M/K) ⧸ galFixing K F M) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    rw [hq]
    refine LinearMap.ext fun x => Subtype.ext ?_
    exact congrArg Additive.ofMul
      (smul_ideleClassMap_restrictNormal K F M σ
        (Additive.toMul (α := IdeleClassGroup F) x)).symm) n
variable {K F M}
end Tower
section PGroup
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
end PGroup
end GroundTheory.ProfCoh


