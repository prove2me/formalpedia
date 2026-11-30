-- Prove2me | Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
-- name    : GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:58:57.424388+00:00
-- url     : https://prove2.me/theorems/8b20fc92-515a-576f-9c2f-8b77b8a01b12
-- title:
--   Degree One
-- statement:
--   Definitions and structural lemmas for Degree One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean

import Mathlib
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits groupCohomology
universe u
section Complex
variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{u} R) ℕ)
end Complex
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section Comparison
variable (A : Rep.{u} k G) [IsDiscreteRep A]
end Comparison
section InflationRestriction
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
noncomputable def invariantsIncl :
    Rep.res (1 : N →* PUnit.{u + 1})
        (Rep.res (1 : PUnit.{u + 1} →* G ⧸ N) (A.quotientToInvariants N)) ⟶
      Rep.res N.subtype A :=
  Rep.ofHom ⟨Submodule.subtype _, fun n => by
    ext x
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, MonoidHom.one_apply, map_one,
      Module.End.one_apply, Submodule.subtype_apply]
    exact (x.2 n).symm⟩
end InflationRestriction
end GroundTheory.ProfCoh


