-- Prove2me | solution 1 for GroundTheory.ProfCoh.cochainsComplex_d_one_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:39.535242+00:00
-- url     : https://prove2.me/submissions/e5a8625c-b6a5-4ae7-8e1e-722a65d07be8

import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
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
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : locallyConstantCochains A 1) (g : Fin 2 → G) :
    (((cochainsComplex A).d 1 2).hom f).1 g =
      A.ρ (g 0) (f.1 fun _ => g 1) - f.1 (fun _ => g 0 * g 1) + f.1 (fun _ => g 0) := by
  have h := cochainsComplex_d A 1
  simp only [Nat.reduceAdd] at h
  rw [h]
  change (inhomogeneousCochains.d A 1).hom f.1 g = _
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two]
  have e1 : (fun i : Fin 1 => g i.succ) = fun _ => g 1 := funext fun i => by
    rw [Subsingleton.elim i 0]; rfl
  have e2 : Fin.contractNth 0 (· * ·) g = fun _ => g 0 * g 1 := funext fun i => by
    rw [Subsingleton.elim i 0, Fin.contractNth_apply_of_eq _ _ _ _ rfl]; rfl
  have e3 : Fin.contractNth 1 (· * ·) g = fun _ => g 0 := funext fun i => by
    rw [Subsingleton.elim i 0, Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]; rfl
  rw [e1, e2, e3]
  simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, Fin.val_one, Nat.reduceAdd,
    even_two, Even.neg_pow, one_pow]
  abel
end GroundTheory.ProfCoh
