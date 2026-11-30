-- Prove2me | Definitions.hex_63.hex_9e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelLevPfX
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafRelLevPfX
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:38:30.759735+00:00
-- url     : https://prove2.me/theorems/639e3bd8-c46c-549a-b1ba-617d878dfc5f
-- title:
--   Leaf Rel Lev Pf X
-- statement:
--   Definitions and structural lemmas for Leaf Rel Lev Pf X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRelLevPfX.lean

import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelHocPfX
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity.TubeCut
instance discPL : PreservesLimitsOfSize.{0, 0} disc :=
  inferInstanceAs (PreservesLimitsOfSize.{0, 0} (Functor.const SimplexCategoryᵒᵖ : PSh ⥤ _))
instance discPC : PreservesColimitsOfSize.{0, 0} disc :=
  inferInstanceAs (PreservesColimitsOfSize.{0, 0} (Functor.const SimplexCategoryᵒᵖ : PSh ⥤ _))
def pbMapIso {C D : Type*} [Category C] [Category D] (Fn : C ⥤ D) {B G A' A : C} (g : G ⟶ B) (a : A' ⟶ A)
    (π' : A' ⟶ B) (π : A ⟶ B) (h : a ≫ π = π') [HasPullback π' g] [HasPullback π g]
    [HasPullback (Fn.map π') (Fn.map g)] [HasPullback (Fn.map π) (Fn.map g)]
    [PreservesLimit (cospan π' g) Fn] [PreservesLimit (cospan π g) Fn] :
    Arrow.mk (Fn.map (pullback.map π' g π g a (𝟙 _) (𝟙 _) (by simp [h]) (by simp))) ≅
    Arrow.mk (pullback.map (Fn.map π') (Fn.map g) (Fn.map π) (Fn.map g) (Fn.map a) (𝟙 _) (𝟙 _)
      (by simp [← Fn.map_comp, h]) (by simp)) :=
  Arrow.isoMk (PreservesPullback.iso Fn π' g) (PreservesPullback.iso Fn π g) (by
    apply pullback.hom_ext
    · simp only [Arrow.mk_hom, Category.assoc, pullback.lift_fst, PreservesPullback.iso_hom_fst,
        PreservesPullback.iso_hom_fst_assoc, ← Fn.map_comp]
    · simp only [Arrow.mk_hom, Category.assoc, pullback.lift_snd, PreservesPullback.iso_hom_snd, ← Fn.map_comp, Category.comp_id])
end LateralTheory.CohomologicalPurity.TubeCut


