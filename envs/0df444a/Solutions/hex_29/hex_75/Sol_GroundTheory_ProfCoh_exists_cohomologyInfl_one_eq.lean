-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_cohomologyInfl_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:01:17.7105+00:00
-- url     : https://prove2.me/submissions/185c5045-1bc7-47e3-b31d-454c757b37d8

import Mathlib
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Theorems.hex_d7.hex_81.Thm_P2M_GroundTheory_ProfCoh_homology__succ_eq_zero_iff_e4b9472ff267
import Theorems.hex_62.hex_1b.Thm_GroundTheory_ProfCoh_exists_iCycles_eq_of_d_eq_zero
import Theorems.hex_29.hex_3d.Thm_P2M_GroundTheory_ProfCoh_homology__surjective_f0458ff33caf
import Theorems.hex_4a.hex_0e.Thm_GroundTheory_ProfCoh_iCycles_injective
import Theorems.hex_48.hex_7f.Thm_GroundTheory_ProfCoh_isLocallyConstant_cochain_zero
import Theorems.hex_d5.hex_b7.Thm_GroundTheory_ProfCoh_cohomologyToGroupCohomology_one_injective
import Theorems.hex_6c.hex_8c.Thm_GroundTheory_ProfCoh_map_cohomologyToGroupCohomology_apply
import Theorems.hex_11.hex_b6.Thm_GroundTheory_ProfCoh_map_subtype_cohomologyToGroupCohomology_apply
import Theorems.hex_8b.hex_8d.Thm_GroundTheory_ProfCoh_isLocallyConstant_of_comp_isQuotientMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : cohomology A 1)
    (hres : (cohomologyRes A N 1).hom h = 0) : ∃ y, (cohomologyInfl A N 1).hom y = h := by
  have hg : (groupCohomology.map N.subtype (𝟙 _) 1).hom
      ((cohomologyToGroupCohomology A 1).hom h) = 0 := by
    rw [map_subtype_cohomologyToGroupCohomology_apply, hres, map_zero]
  have hker : (cohomologyToGroupCohomology A 1).hom h ∈ LinearMap.ker (H1InfRes A N).g.hom := hg
  rw [← (H1InfRes_exact A N).moduleCat_range_eq_ker] at hker
  obtain ⟨y', hy'⟩ := hker
  obtain ⟨Y, rfl⟩ := homologyπ_surjective (inhomogeneousCochains (A.quotientToInvariants N)) 1 y'
  obtain ⟨z, rfl⟩ := homologyπ_surjective (cochainsComplex A) 1 h
  have hy0 := hy'
  change (HomologicalComplex.homologyMap (groupCohomology.cochainsMap (QuotientGroup.mk' N)
      (Rep.ofHom (A.ρ.quotientToInvariants_lift N))) 1).hom
      (((inhomogeneousCochains (A.quotientToInvariants N)).homologyπ 1).hom Y) =
    (HomologicalComplex.homologyMap (cochainsComplexι A) 1).hom
      (((cochainsComplex A).homologyπ 1).hom z) at hy'
  rw [homologyMap_homologyπ_apply, homologyMap_homologyπ_apply, ← sub_eq_zero, ← map_sub] at hy'
  obtain ⟨w, hw⟩ := (homologyπ_succ_eq_zero_iff _ 0 _).1 hy'
  rw [map_sub, iCycles_cyclesMap_apply, iCycles_cyclesMap_apply] at hw

  let Yc := ((inhomogeneousCochains (A.quotientToInvariants N)).iCycles 1).hom Y
  let w' : locallyConstantCochains A 0 := ⟨w, isLocallyConstant_cochain_zero A w⟩
  let D : locallyConstantCochains A 1 := ((cochainsComplex A).d 0 1).hom w'
  let Z : locallyConstantCochains A 1 := ((cochainsComplex A).iCycles 1).hom z
  have hD : ((cochainsComplexι A).f 1).hom D = (inhomogeneousCochains A).d 0 1 w :=
    hom_f_d_apply (cochainsComplexι A) 0 1 w'
  have hF : IsLocallyConstant (((groupCohomology.cochainsMap (QuotientGroup.mk' N)
      (Rep.ofHom (A.ρ.quotientToInvariants_lift N))).f 1).hom Yc : (Fin 1 → G) → A) := by
    rw [sub_eq_iff_eq_add.mp hw.symm, ← hD]
    exact D.2.add Z.2
  let q : (Fin 1 → G) → (Fin 1 → G ⧸ N) := Pi.map fun _ => QuotientGroup.mk
  have hq : Topology.IsQuotientMap q :=
    (IsOpenQuotientMap.piMap fun _ => QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  have hYq : IsLocallyConstant ((Yc : (Fin 1 → G ⧸ N) → _) ∘ q) :=
    IsLocallyConstant.desc _ Subtype.val hF Subtype.val_injective
  have hY : IsLocallyConstant (Yc : (Fin 1 → G ⧸ N) → _) :=
    isLocallyConstant_of_comp_isQuotientMap hq hYq
  let Ylc : locallyConstantCochains (A.quotientToInvariants N) 1 := ⟨Yc, hY⟩
  have hd : ((cochainsComplex (A.quotientToInvariants N)).d 1 (1 + 1)).hom Ylc = 0 := by
    apply (ModuleCat.mono_iff_injective ((cochainsComplexι (A.quotientToInvariants N)).f 2)).1
      inferInstance
    rw [map_zero]
    exact (hom_f_d_apply (cochainsComplexι (A.quotientToInvariants N)) 1 2 Ylc).trans
      (iCycles_d_apply _ 1 2 Y)
  obtain ⟨zY, hzY⟩ := exists_iCycles_eq_of_d_eq_zero (cochainsComplex (A.quotientToInvariants N)) 1 Ylc hd
  refine ⟨((cochainsComplex (A.quotientToInvariants N)).homologyπ 1).hom zY, ?_⟩
  apply cohomologyToGroupCohomology_one_injective A
  refine (map_cohomologyToGroupCohomology_apply A N 1 _).symm.trans ?_
  have hcyc : (HomologicalComplex.cyclesMap (cochainsComplexι (A.quotientToInvariants N)) 1).hom zY
      = Y := by
    apply iCycles_injective
    rw [iCycles_cyclesMap_apply, hzY]
    rfl
  change (groupCohomology.map (QuotientGroup.mk' N) (Rep.ofHom (A.ρ.quotientToInvariants_lift N))
      1).hom ((HomologicalComplex.homologyMap (cochainsComplexι (A.quotientToInvariants N)) 1).hom
        (((cochainsComplex (A.quotientToInvariants N)).homologyπ 1).hom zY)) = _
  rw [homologyMap_homologyπ_apply, hcyc]
  exact hy0
end GroundTheory.ProfCoh
