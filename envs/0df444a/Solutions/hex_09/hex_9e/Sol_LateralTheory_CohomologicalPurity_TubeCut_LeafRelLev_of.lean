-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafRelLev_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:00:11.589824+00:00
-- url     : https://prove2.me/submissions/1a6686da-bcbf-4a52-b5e8-9d2bab62a9e7

import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelHocPfX
import Definitions.hex_63.hex_9e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelLevPfX
import Theorems.hex_f7.hex_f1.Thm_LateralTheory_CohomologicalPurity_TubeCut_psh_pb
import Theorems.hex_7c.hex_6f.Thm_LateralTheory_CohomologicalPurity_TubeCut_inj_aug_RRelL
import Theorems.hex_ba.hex_9c.Thm_LateralTheory_CohomologicalPurity_TubeCut_inj_nat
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : LeafRelLev := by
  intro hL J _ D' D α Y G g c' c hc' hc h h' n
  have hj : ∀ j, α.app j ≫ c j = c' j := fun j => congrArg (fun t => NatTrans.app t (op (SimplexCategory.mk 0))) (h j)
  have hn : ((hocF J).map α).app n ≫ (aug c hc).app n = (aug c' hc').app n := congrArg (fun t => NatTrans.app t n) h'
  refine ⟨Fin (n.unop.len + 1) ⥤ J, fun σ => σ.obj 0, fun σ => disc.obj (pullback (c' (σ.obj 0)) g),
    fun σ => disc.obj (pullback (c (σ.obj 0)) g),
    Cofan.mk (disc.obj (pullback ((aug c' hc').app n) g)) (fun σ => disc.map (pullback.map _ _ _ _ (inj D' n σ)
      (𝟙 _) (𝟙 _) (by simp [inj_aug_RRelL]) (by simp))),
    Cofan.mk (disc.obj (pullback ((aug c hc).app n) g)) (fun σ => disc.map (pullback.map _ _ _ _ (inj D n σ)
      (𝟙 _) (𝟙 _) (by simp [inj_aug_RRelL]) (by simp))),
    fun σ => disc.map (pullback.map _ _ _ _ (α.app (σ.obj 0)) (𝟙 _) (𝟙 _) (by simp [hj]) (by simp)),
    disc.map (pullback.map _ _ _ _ (((hocF J).map α).app n) (𝟙 _) (𝟙 _) (by simp [hn]) (by simp)),
    ⟨isColimitCofanMkObjOfIsColimit disc _ _ (psh_pb _ (hL J D' n) _ g _ (inj_aug_RRelL D' c' hc' n)).some⟩,
    ⟨isColimitCofanMkObjOfIsColimit disc _ _ (psh_pb _ (hL J D n) _ g _ (inj_aug_RRelL D c hc n)).some⟩, ?_, ?_, ?_⟩
  · intro σ
    change disc.map _ ≫ disc.map _ = disc.map _ ≫ disc.map _
    rw [← disc.map_comp, ← disc.map_comp]
    congr 1
    apply pullback.hom_ext <;>
      simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc, Category.comp_id]
    rw [inj_nat]
  · intro σ
    exact ⟨(pbMapIso disc g (α.app (σ.obj 0)) (c' (σ.obj 0)) (c (σ.obj 0)) (hj _)).symm⟩
  · exact ⟨disc.mapArrow.mapIso (pbMapIso ((evaluation _ _).obj n) (disc.map g) ((hocF J).map α) (aug c' hc') (aug c hc) h').symm⟩
end LateralTheory.CohomologicalPurity.TubeCut
