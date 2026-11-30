-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.LeafKumSecSurj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:51:42.392995+00:00
-- url     : https://prove2.me/submissions/ccb1aecf-cf6f-4c70-a87e-a491aa5b5022

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Theorems.hex_bf.hex_b8.Thm_LateralTheory_E_H2CurveOrder_LeafKumSecSurjPf_surj_of_mem
import Theorems.hex_16.hex_82.Thm_LateralTheory_E_H2CurveOrder_LeafKumSecSurjPf_kum_le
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf
theorem _root_.solution (hR : LeafUnitRoot) : LateralTheory.E.H2CurveOrder.KummerH0Surjection.LeafKumSecSurj := by
  intro q _ U hq s
  apply surj_of_mem
  apply Scheme.etaleTopology.superset_covering (kum_le q s)
  have hS : Presheaf.imageSieve (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)) s ∈
      Scheme.etaleTopology U := @Presheaf.imageSieve_mem _ _ Scheme.etaleTopology _ _ _ _ _ _ _ _ (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)) (Presheaf.isLocallySurjective_toSheafify' (J := Scheme.etaleTopology) _) (op U) s
  refine Scheme.etaleTopology.transitive hS _ ?_
  rintro V f ⟨b, hb⟩
  rw [Presheaf.pullback_imageSieve]
  have hqV : IsUnit (q : Γ(V, ⊤)) := by simpa using hq.map f.appTop.hom
  have key := hR q V hqV (Additive.toMul b.down)
  have e : unitsToSec V (Additive.ofMul (Additive.toMul b.down)) = Gm.obj.map f.op s := hb
  rw [e] at key
  exact key
end LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf
