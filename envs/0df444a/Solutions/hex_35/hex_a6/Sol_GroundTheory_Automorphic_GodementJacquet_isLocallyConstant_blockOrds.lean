-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.isLocallyConstant_blockOrds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:10.43013+00:00
-- url     : https://prove2.me/submissions/39582580-7af8-4402-9af7-34d084fc8dec

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Theorems.hex_21.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_mul
import Theorems.hex_fe.hex_a2.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_of_mem_integralGL
import Theorems.hex_f8.hex_e3.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_of_forall_mul
import Theorems.hex_8c.hex_93.Thm_GroundTheory_Automorphic_GodementJacquet_isOpen_leviIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution :
    IsLocallyConstant fun m : levi F n β => fun b : Set.range β => blockOrd F b m :=
  isLocallyConstant_of_forall_mul fun m => ⟨leviIntegral F n β, isOpen_leviIntegral, fun k hk => by
    funext b
    rw [blockOrd_mul, blockOrd_of_mem_integralGL b (Subgroup.mem_subgroupOf.1 hk), add_zero]⟩
end GroundTheory.Automorphic.GodementJacquet
