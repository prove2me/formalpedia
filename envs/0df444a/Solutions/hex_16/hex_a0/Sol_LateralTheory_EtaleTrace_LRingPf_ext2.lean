-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.ext2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:39:59.97912+00:00
-- url     : https://prove2.me/submissions/eda8b55b-d1f3-4b9a-a18c-a74466e1cb5d

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Theorems.hex_36.hex_9b.Thm_LateralTheory_EtaleTrace_LRingPf_tmul_eq
import Theorems.hex_2e.hex_fa.Thm_LateralTheory_EtaleTrace_LRingPf_ext1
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable {R A M N P : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module A P]
namespace LateralTheory.EtaleTrace.LRingPf
theorem _root_.solution {f g : A ⊗[R] M →ₗ[A] A ⊗[R] N →ₗ[A] P}
    (H : ∀ x y, f ((1 : A) ⊗ₜ x) ((1 : A) ⊗ₜ y) = g ((1 : A) ⊗ₜ x) ((1 : A) ⊗ₜ y)) : f = g := by
  apply LinearMap.ext; intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rw [tmul_eq, map_smul, map_smul]; congr 1; exact ext1 (H x)
  | add u u' hu hu' => rw [map_add, map_add, hu, hu']
end LateralTheory.EtaleTrace.LRingPf
