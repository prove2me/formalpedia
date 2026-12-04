-- Prove2me | Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
-- name    : GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T08:34:05.505504+00:00
-- url     : https://prove2.me/theorems/6afae702-4439-518e-b68a-79668f4d2104
-- title:
--   Subsingleton Cohomology One Gal Units Subgroup Of
-- statement:
--   Definitions and structural lemmas for Subsingleton Cohomology One Gal Units Subgroup Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/SubsingletonCohomologyOneGalUnitsSubgroupOf.lean

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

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
open CategoryTheory
universe u
section Formation
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C]
end Formation
section Local
variable {K Ksep : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {l : ℕ}
noncomputable abbrev kummerSequenceResRes (l : ℕ) (U : Subgroup Gal(Ksep/K)) (N : Subgroup U) :
    ShortComplex (Rep (ULift.{0} ℤ) N) :=
  ((kummerSequence K Ksep l).map (Rep.resFunctor U.subtype)).map (Rep.resFunctor N.subtype)
instance isDiscreteRep_kummerSequenceResRes_X₁ (l : ℕ) (U : Subgroup Gal(Ksep/K)) (N : Subgroup U) :
    IsDiscreteRep (kummerSequenceResRes (K := K) (Ksep := Ksep) l U N).X₁ :=
  isDiscreteRep_res_subtype _ _
instance isDiscreteRep_kummerSequenceResRes_X₂ (l : ℕ) (U : Subgroup Gal(Ksep/K)) (N : Subgroup U) :
    IsDiscreteRep (kummerSequenceResRes (K := K) (Ksep := Ksep) l U N).X₂ :=
  isDiscreteRep_res_subtype _ _
instance isDiscreteRep_kummerSequenceResRes_X₃ (l : ℕ) (U : Subgroup Gal(Ksep/K)) (N : Subgroup U) :
    IsDiscreteRep (kummerSequenceResRes (K := K) (Ksep := Ksep) l U N).X₃ :=
  isDiscreteRep_res_subtype _ _
instance isDiscreteRep_res_res_galRootsOfUnity (U : Subgroup Gal(Ksep/K)) :
    IsDiscreteRep (Rep.res U.subtype (galRootsOfUnity.{0} K Ksep l)) :=
  isDiscreteRep_res_subtype _ _
instance isDiscreteRep_res_res_galUnits (U : Subgroup Gal(Ksep/K)) :
    IsDiscreteRep (Rep.res U.subtype (galUnits.{0} K Ksep)) :=
  isDiscreteRep_res_subtype _ _
instance isDiscreteRep_res_res_res_galUnits (U : Subgroup Gal(Ksep/K)) (N : Subgroup U) :
    IsDiscreteRep (Rep.res N.subtype (Rep.res U.subtype (galUnits.{0} K Ksep))) :=
  isDiscreteRep_res_subtype _ _
instance isDiscreteRep_res_res_res_galRootsOfUnity (U : Subgroup Gal(Ksep/K)) (N : Subgroup U) :
    IsDiscreteRep (Rep.res N.subtype (Rep.res U.subtype (galRootsOfUnity.{0} K Ksep l))) :=
  isDiscreteRep_res_subtype _ _
end Local
end GroundTheory.ProfCoh


