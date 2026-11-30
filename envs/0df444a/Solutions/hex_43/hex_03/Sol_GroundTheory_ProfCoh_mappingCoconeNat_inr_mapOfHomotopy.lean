-- Prove2me | solution 1 for GroundTheory.ProfCoh.mappingCoconeNat.inr_mapOfHomotopy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:50:51.982135+00:00
-- url     : https://prove2.me/submissions/72307c15-3af1-4a60-9f22-402e45f15f8e

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
import Theorems.hex_ff.hex_94.Thm_GroundTheory_ProfCoh_mappingCoconeNat_mapOfHomotopy_fst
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


attribute [reassoc (attr := simp)] GroundTheory.ProfCoh.mappingCoconeNat.mapOfHomotopy_fst

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L K' L' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  {α : K ⟶ K'} {β : L ⟶ L'}
namespace GroundTheory.ProfCoh.mappingCoconeNat
theorem _root_.solution (h : Homotopy (f ≫ β) (α ≫ f')) :
    inr f ≫ mapOfHomotopy h = shiftNegOneMap β ≫ inr f' := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun y => Prod.ext ?_ ?_)
  · exact (α.f n).hom.map_zero
  · change (shiftNegOneMapF β n).hom y - (homotopyShiftF h n).hom 0 = (shiftNegOneMapF β n).hom y
    rw [map_zero, sub_zero]
end GroundTheory.ProfCoh.mappingCoconeNat
