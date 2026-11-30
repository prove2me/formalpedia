-- Prove2me | solution 1 for LateralTheory.E.H0Kernel.freePresheaf_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:42.50767+00:00
-- url     : https://prove2.me/submissions/570de536-3b0f-4a26-b4e2-7c631f45526f

import Mathlib
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
import Theorems.hex_ea.hex_d5.Thm_LateralTheory_E_H0Kernel_gen_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Kernel
universe w v u
variable {S : Type u} [Category.{0} S] (J : GrothendieckTopology S) (R : Type 1) [Ring R]
variable {R}
namespace LateralTheory.E.H0Kernel
theorem _root_.solution {U : S} {F : Sᵒᵖ ⥤ ModuleCat.{1} R} (f g : (FP R).obj U ⟶ F)
    (h : f.app (op U) (gen (𝟙 U)) = g.app (op U) (gen (𝟙 U))) : f = g := by
  ext ⟨V⟩ : 2
  apply ModuleCat.free_hom_ext
  rintro ⟨b⟩
  change f.app (op V) (gen b) = g.app (op V) (gen b)
  have hb : gen (R := R) b = ((FP R).obj U).map b.op (gen (𝟙 U)) := by rw [gen_map, Category.comp_id]
  rw [hb, NatTrans.naturality_apply, NatTrans.naturality_apply, h]
end LateralTheory.E.H0Kernel
