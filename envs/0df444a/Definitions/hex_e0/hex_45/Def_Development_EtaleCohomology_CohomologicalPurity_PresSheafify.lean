-- Prove2me | Definitions.hex_e0.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_PresSheafify
-- name    : Development_EtaleCohomology_CohomologicalPurity_PresSheafify
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:58.366209+00:00
-- url     : https://prove2.me/theorems/e045c416-8c98-5a32-90ad-462a6390741f
-- title:
--   Pres Sheafify
-- statement:
--   Definitions and structural lemmas for Pres Sheafify, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/PresSheafify.lean

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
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
namespace LateralTheory.CohomologicalPurity.Bd.PushPf
variable (R : Type) [CommRing R]
instance pres_ulift : PreservesColimitsOfShape WalkingSpan uliftFunctor.{1, 0} := inferInstance
instance pres_freeMod : PreservesColimitsOfShape WalkingSpan (ModuleCat.free.{1} (ULift.{1} R)) :=
  (ModuleCat.adj (ULift.{1} R)).leftAdjoint_preservesColimits.preservesColimitsOfShape
instance pres_freeP : PreservesColimitsOfShape WalkingSpan (freeP R) := by
  unfold freeP; infer_instance
instance pres_sheafify : PreservesColimitsOfShape WalkingSpan
    (presheafToSheaf Scheme.etaleTopology.{0} (ModuleCat.{1} (ULift.{1} R))) := inferInstance
instance pres_free : PreservesColimitsOfShape WalkingSpan (free R) := by
  unfold free; infer_instance
instance pres_eval (k : ℕ) : PreservesColimitsOfShape WalkingSpan
    ((evaluation SimplexCategoryᵒᵖ PSh).obj (op (SimplexCategory.mk k))) := inferInstance
def isoN (k : ℕ) : chainsN R ⋙ HomologicalComplex.eval _ _ k ≅
    (evaluation SimplexCategoryᵒᵖ PSh).obj (op (SimplexCategory.mk k)) ⋙ free R :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
instance pres_N (k : ℕ) : PreservesColimitsOfShape WalkingSpan (chainsN R ⋙ HomologicalComplex.eval _ _ k) :=
  preservesColimitsOfShape_of_natIso (isoN R k).symm
theorem hk (k : ℕ) : ComplexShape.embeddingDownNat.f k = -(k : ℤ) := by simp
def isoC (k : ℕ) : chains R ⋙ HomologicalComplex.eval _ _ (-(k : ℤ)) ≅ chainsN R ⋙ HomologicalComplex.eval _ _ k :=
  NatIso.ofComponents (fun X => HomologicalComplex.extendXIso _ _ (hk k))
    (by
      intro X Y f
      change (HomologicalComplex.extendMap ((chainsN R).map f) ComplexShape.embeddingDownNat).f (-(k : ℤ)) ≫ _ =
        _ ≫ ((chainsN R).map f).f k
      rw [HomologicalComplex.extendMap_f _ _ (hk k)]
      simp)
end LateralTheory.CohomologicalPurity.Bd.PushPf


