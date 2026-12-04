-- Prove2me | solution 1 for GroundTheory.ProfCoh.fixedToInvariants_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:49.53601+00:00
-- url     : https://prove2.me/submissions/f1dc3735-66df-4c16-b918-7d3c9cdc635d

import Theorems.hex_0a.hex_8e.Thm_GroundTheory_ProfCoh_coindTrace_hom_apply
import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.CupSymbolPrime
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
section CoresH0

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (U : OpenSubgroup G) (A : Rep.{0} k G)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
private theorem coe_invariantsNorm (a : (Rep.res (U : Subgroup G).subtype A).ρ.invariants) :
    (invariantsNorm U A a : A) = ∑ c : G ⧸ (U : Subgroup G), A.ρ c.out (a : A) := by
  change (coindTrace (U : Subgroup G) A).hom (coindConst U A a).1 = _
  rw [GroundTheory.ProfCoh.coindTrace_hom_apply]
  rfl

end CoresH0
section Formation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (C : Rep ℤ G)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
private theorem coe_invariantsNormLE {U V : OpenSubgroup G} (h : V ≤ U)
    (a : (Rep.res (V : Subgroup G).subtype C).ρ.invariants) :
    (invariantsNormLE C h a : C) =
      ∑ c : (U : Subgroup G) ⧸ (openSubgroupOf U V : Subgroup (U : Subgroup G)), C.ρ c.out (a : C) :=
  coe_invariantsNorm _ _ _

end Formation

end GroundTheory.ProfCoh
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (S : OpenSubgroup Gal(Ω/K)) (x : Abstract.fixedModule Ωˣ (S : Subgroup Gal(Ω/K))) :
    fixedToInvariants ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K))
        (Abstract.norm Ωˣ ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)) (S : Subgroup Gal(Ω/K)) x) =
      invariantsNormLE (galUnitsZ K Ω) (le_top : S ≤ ⊤) (fixedToInvariants (S : Subgroup Gal(Ω/K)) x) := by
  classical
  apply Subtype.ext
  rw [coe_invariantsNormLE]
  change Additive.ofMul (Abstract.normFun Ωˣ _ _ x) = _
  let _ := Fintype.ofFinite (((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)) ⧸
    (S : Subgroup Gal(Ω/K)).subgroupOf ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)))
  rw [Abstract.normFun, finprod_eq_prod_of_fintype, ofMul_prod]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_lhs => rw [← QuotientGroup.out_eq' c]
  rw [Abstract.cosetSMul_mk]
  apply Additive.toMul.injective
  apply Units.ext
  exact (coe_galUnitsHom_apply K Ω _ _).symm
end GroundTheory.ProfCoh
