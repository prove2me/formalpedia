-- Prove2me | solution 1 for LateralTheory.E.LeafDescCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:01:29.415176+00:00
-- url     : https://prove2.me/submissions/a86f2341-07a3-42da-9a99-9d745485b3d0

import Definitions.hex_ca.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
import Definitions.hex_33.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescCut
import Theorems.hex_89.hex_15.Thm_LateralTheory_E_LeafDescCut_zmap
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H1MultiplicativeGroup
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafDescCut
namespace LateralTheory.E.LeafDescCut
theorem _root_.solution (hH : LeafDescH) (hP : LeafDescP) : LateralTheory.E.H1MultiplicativeGroup.LeafDesc := by
  intro hy A _
  obtain ⟨cH, hcH⟩ := hH hy A
  obtain ⟨cP, hcP⟩ := hP A
  refine ⟨fun U => (cH U).symm.trans (cP U), ?_⟩
  intro U V g x hU hV
  obtain ⟨u, hu⟩ : ∃ u : Z1 A U, cls A U u = (cH U).symm ⟨x, hU⟩ := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul ((cH U).symm ⟨x, hU⟩))
    exact ⟨u, by rw [cls, hu]; rfl⟩
  let v : Z1 A V := ⟨tmap A U V g u, zmap A U V g u u.2⟩
  have h1 := hcH U V g u v rfl
  have h2 := hcP U V g u v rfl
  have hv : (cH V).symm ⟨x, hV⟩ = cls A V v := by
    apply (cH V).injective
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [h1, hu, AddEquiv.apply_symm_apply]
  simp only [AddEquiv.trans_apply]
  rw [← hu, hv, h2]
end LateralTheory.E.LeafDescCut
