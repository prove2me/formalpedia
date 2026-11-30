-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.KummerH0Surjection.LeafKumBij_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:42:21.697237+00:00
-- url     : https://prove2.me/submissions/129f2d4b-f572-4f69-bc97-dbff7971a270

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Theorems.hex_7f.hex_d4.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_sec_injective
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.KummerH0Surjection
namespace LateralTheory.E.H2CurveOrder.KummerH0Surjection
theorem _root_.solution (hS : LeafKumSecSurj) : LeafKumBij := by
  intro hy q _ B _ hq
  have hA10 : A10 := hy.2.2.2.2.2.2.2.2.1
  refine hA10 ℤ (sp B) (kumM q) ?_ 0
  intro U ⟨x⟩
  refine ⟨sec_injective _ U, hS q U ?_⟩
  have x' : U ⟶ Spec (CommRingCat.of B) := x
  have h1 : IsUnit ((q : ℕ) : Γ(Spec (CommRingCat.of B), ⊤)) := by
    have := hq.map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
    simpa using this
  simpa using h1.map x'.appTop.hom
end LateralTheory.E.H2CurveOrder.KummerH0Surjection
