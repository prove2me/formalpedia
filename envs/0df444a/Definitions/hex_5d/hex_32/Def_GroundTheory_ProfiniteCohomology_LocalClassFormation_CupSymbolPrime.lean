-- Prove2me | Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:02:30.460479+00:00
-- url     : https://prove2.me/theorems/5d323465-92e3-5287-ac03-756155a7fb3a
-- title:
--   Cup Symbol Prime
-- statement:
--   Definitions and structural lemmas for Cup Symbol Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean

import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
namespace GroundTheory.ProfCoh.CupSymbolPrime
open CategoryTheory MonoidalCategory
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
abbrev openSubgroupOf (U V : OpenSubgroup G) : OpenSubgroup (U : Subgroup G) where
  toSubgroup := (V : Subgroup G).subgroupOf U
  isOpen' := V.isOpen.preimage continuous_subtype_val

end
section CoresH0

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (U : OpenSubgroup G) (A : Rep.{0} k G)

def coindConst (a : (Rep.res (U : Subgroup G).subtype A).ρ.invariants) :
    (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A)).ρ.invariants :=
  ⟨⟨fun _ => a.1, fun u _ => (a.2 u).symm⟩, fun _ => rfl⟩

noncomputable def invariantsNorm (a : (Rep.res (U : Subgroup G).subtype A).ρ.invariants) :
    A.ρ.invariants :=
  ((Rep.invariantsFunctor k G).map (coindTrace (U : Subgroup G) A)).hom (coindConst U A a)


end CoresH0
section Formation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (C : Rep ℤ G)

def invariantsSubgroupOf {U V : OpenSubgroup G} (_h : V ≤ U)
    (a : (Rep.res (V : Subgroup G).subtype C).ρ.invariants) :
    (Rep.res (openSubgroupOf U V : Subgroup (U : Subgroup G)).subtype
      (Rep.res (U : Subgroup G).subtype C)).ρ.invariants :=
  ⟨a.1, fun w => a.2 ⟨w.1.1, w.2⟩⟩

noncomputable def invariantsNormLE {U V : OpenSubgroup G} (h : V ≤ U)
    (a : (Rep.res (V : Subgroup G).subtype C).ρ.invariants) :
    (Rep.res (U : Subgroup G).subtype C).ρ.invariants :=
  invariantsNorm (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype C) (invariantsSubgroupOf C h a)


end Formation
section Comp

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

def contCharComp (χ : Additive G →ₜ+ QZ) (φ : H →* G) (hφ : Continuous φ) : Additive H →ₜ+ QZ :=
  χ.comp ⟨MonoidHom.toAdditive φ, hφ⟩


end Comp

end GroundTheory.ProfCoh.CupSymbolPrime
namespace GroundTheory.ProfCoh
noncomputable abbrev invariantsNormLE := @CupSymbolPrime.invariantsNormLE
abbrev contCharComp := @CupSymbolPrime.contCharComp
end GroundTheory.ProfCoh
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
section Top
variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
end Top
section Subgroups
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
omit [IsSepClosure K Ω] in

instance isDiscreteRep_res_galUnitsZ (S : Subgroup Gal(Ω/K)) :
    IsDiscreteRep (Rep.res S.subtype (galUnitsZ K Ω)) :=
  isDiscreteRep_res_subtype _ _
def fixedToInvariants (H : Subgroup Gal(Ω/K)) (u : Abstract.fixedModule Ωˣ H) :
    (Rep.res H.subtype (galUnitsZ K Ω)).ρ.invariants :=
  ⟨Additive.ofMul (u : Ωˣ), fun h => by
    apply Additive.toMul.injective
    apply Units.ext
    exact (coe_galUnitsHom_apply K Ω (h : Gal(Ω/K)) _).trans
      ((mem_fixedModule_units_iff' H (u : Ωˣ)).1 u.2 h h.2)⟩
end Subgroups
section Transport
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
end Transport
section OpenSubgroup
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
noncomputable def galUnitsZOpenHom (U : OpenSubgroup Gal(Ω/K)) :
    Rep.res (galFixedFieldEquivOpen U).toMonoidHom
        (Rep.res (U : Subgroup Gal(Ω/K)).subtype (galUnitsZ K Ω)) ⟶
      galUnitsZ (fixedField (U : Subgroup Gal(Ω/K))) Ω :=
  Rep.ofHom ⟨(AddMonoidHom.id (Additive Ωˣ)).toIntLinearMap, fun σ => by
    ext x
    rfl⟩
end OpenSubgroup
section Prime
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
end Prime
end GroundTheory.ProfCoh


