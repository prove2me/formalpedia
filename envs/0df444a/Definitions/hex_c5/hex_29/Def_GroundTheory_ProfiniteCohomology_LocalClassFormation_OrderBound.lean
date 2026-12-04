-- Prove2me | Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T22:35:27.656713+00:00
-- url     : https://prove2.me/theorems/c529a632-e294-55ee-8e5a-01fbd6f2af03
-- title:
--   Order Bound
-- statement:
--   Definitions and structural lemmas for Order Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderBound.lean

import Mathlib
import Definitions.hex_f8.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderCyclic
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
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
open CategoryTheory CategoryTheory.Limits IntermediateField
universe u
section Transport
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
noncomputable def subgroupEquivGalFixedField (H : Subgroup Gal(L/K)) :
    H ≃* Gal(L/fixedField H) :=
  (MulEquiv.subgroupCongr (fixingSubgroup_fixedField H).symm).trans
    (fixingSubgroupEquiv (fixedField H))
noncomputable def groupCohomologyResGalUnitsIso (H : Subgroup Gal(L/K)) (n : ℕ) :
    groupCohomology (Rep.res H.subtype (galUnits.{u} K L)) n ≅
      groupCohomology (galUnits.{u} (fixedField H) L) n :=
  groupCohomology.mapIso (subgroupEquivGalFixedField H) (LinearEquiv.refl _ _)
    (fun _ => LinearMap.ext fun _ => rfl) n
end Transport
section Step
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
def openNormalOfNormal (N : Subgroup Gal(L/K)) [N.Normal] : OpenNormalSubgroup Gal(L/K) where
  toSubgroup := N
  isOpen' := isOpen_discrete _
  isNormal' := inferInstance
end Step
section Solvable
end Solvable
section Bound
end Bound
section Main
variable {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
end Main
end GroundTheory.ProfCoh


