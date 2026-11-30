-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.measurableSet_blockOrds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:48.089128+00:00
-- url     : https://prove2.me/submissions/c6eaa60a-3927-4a7b-9339-d495c69ec24a

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Theorems.hex_35.hex_a6.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_blockOrds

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
theorem _root_.solution (P : (Set.range β → ℤ) → Prop) :
    MeasurableSet {m : levi F n β | P fun b => blockOrd F b m} :=
  (isLocallyConstant_blockOrds (F := F) (β := β) {v | P v}).measurableSet
end GroundTheory.Automorphic.GodementJacquet
