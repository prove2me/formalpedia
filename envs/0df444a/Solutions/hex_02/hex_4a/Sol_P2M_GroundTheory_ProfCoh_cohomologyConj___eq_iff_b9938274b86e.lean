-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyConj___eq_iff_b9938274b86e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:33:12.382136+00:00
-- url     : https://prove2.me/submissions/8040046b-c683-4fb2-8a59-6e3f34c1cb33

import Theorems.hex_f7.hex_ab.Thm_P2M_GroundTheory_ProfCoh_cohomology__cohomologyMapAlong_3e9475dce34d
import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Theorems.hex_4a.hex_f8.Thm_GroundTheory_ProfCoh_cochainsComplex_d_zero_apply
import Theorems.hex_e8.hex_9e.Thm_GroundTheory_ProfCoh_fin_one_eq_const
import Theorems.hex_d7.hex_81.Thm_P2M_GroundTheory_ProfCoh_homology__succ_eq_zero_iff_e4b9472ff267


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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (z : _root_.GroundTheory.ProfCoh.cocycles (Rep.res N.subtype A) 1) (g : G) :
    (cohomologyConj A N 1 g).hom ((cohomologyπ _ 1).hom z) = (cohomologyπ _ 1).hom z ↔
      ∃ a : A, ∀ n : N, A.ρ g (cocycleOneApply A N z (GroundTheory.GroupCoh.conjHom N g n)) -
        cocycleOneApply A N z n = A.ρ n a - a := by
  rw [cohomologyConj, (elementwise_of% @P2M_GroundTheory_ProfCoh_cohomology__cohomologyMapAlong_3e9475dce34d), ← sub_eq_zero, ← map_sub]
  change ((cochainsComplex (Rep.res N.subtype A)).homologyπ (0 + 1)).hom _ = 0 ↔ _
  rw [homologyπ_succ_eq_zero_iff, map_sub, iCycles_cyclesMap_apply]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.1 Fin.elim0, fun n => ?_⟩
    have := congrArg (fun c : locallyConstantCochains (Rep.res N.subtype A) 1 => c.1 fun _ => n) hw
    exact this.symm.trans (cochainsComplex_d_zero_apply (Rep.res N.subtype A) w fun _ => n)
  · rintro ⟨a, ha⟩
    refine ⟨⟨fun _ => a, IsLocallyConstant.const _⟩, ?_⟩
    apply Subtype.ext
    funext x
    rw [cochainsComplex_d_zero_apply, fin_one_eq_const x]
    exact (ha (x 0)).symm
end GroundTheory.ProfCoh
