-- Prove2me | Definitions.hex_36.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChPushPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafChPushPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:37:49.528872+00:00
-- url     : https://prove2.me/theorems/36b2c396-4d82-5f64-a55d-4fdd86a85838
-- title:
--   Leaf Ch Push Pf
-- statement:
--   Definitions and structural lemmas for Leaf Ch Push Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChPushPf.lean

import Definitions.hex_8a.hex_6c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.TubeCut
section
variable (R : Type) [CommRing R]
instance pcFreeP : PreservesColimitsOfShape WalkingSpan (freeP R) := by
  have : PreservesColimitsOfShape WalkingSpan (ModuleCat.free (ULift.{1} R)) :=
    (ModuleCat.adj (ULift.{1} R)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesColimitsOfShape WalkingSpan (uliftFunctor.{1, 0} ⋙ ModuleCat.free (ULift.{1} R)) :=
    inferInstance
  unfold freeP; infer_instance
instance pcFree : PreservesColimitsOfShape WalkingSpan (free R) := by
  unfold free; infer_instance
instance pcWhisk : PreservesColimitsOfShape WalkingSpan ((SimplicialObject.whiskering _ _).obj (free R)) := by
  unfold SimplicialObject.whiskering; infer_instance
instance preservesSpanColimitsFaceMapComplex : PreservesColimitsOfShape WalkingSpan (AlgebraicTopology.alternatingFaceMapComplex (Shv R)) := by
  refine HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun n => ?_)
  have e : AlgebraicTopology.alternatingFaceMapComplex (Shv R) ⋙ HomologicalComplex.eval _ _ n ≅
      (evaluation _ _).obj (op (SimplexCategory.mk n)) :=
    NatIso.ofComponents (fun X => Iso.refl _) (fun f => by
      dsimp; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  exact preservesColimitsOfShape_of_natIso e.symm
instance pcExt : PreservesColimitsOfShape WalkingSpan
    (ComplexShape.embeddingDownNat.extendFunctor (Shv R)) := by
  refine HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun i => ?_)
  by_cases h : ∃ j, ComplexShape.embeddingDownNat.f j = i
  · obtain ⟨j, hj⟩ := h
    have e : ComplexShape.embeddingDownNat.extendFunctor (Shv R) ⋙ HomologicalComplex.eval _ _ i ≅
        HomologicalComplex.eval _ _ j :=
      NatIso.ofComponents (fun K => K.extendXIso _ hj) (fun f => by
        change (HomologicalComplex.extendMap f _).f i ≫ _ = _ ≫ f.f j
        rw [HomologicalComplex.extendMap_f _ _ hj]; simp)
    exact preservesColimitsOfShape_of_natIso e.symm
  · refine Functor.preservesColimitsOfShape_of_isZero _ ?_ _
    rw [Functor.isZero_iff]
    intro K
    exact K.isZero_extend_X _ i (fun j hj => h ⟨j, hj⟩)
instance pcChains : PreservesColimitsOfShape WalkingSpan (chains R) := by
  unfold chains chainsN; infer_instance
end
end LateralTheory.CohomologicalPurity.TubeCut


