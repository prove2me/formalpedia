-- Prove2me | Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
-- name    : GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:23:35.955184+00:00
-- url     : https://prove2.me/theorems/90aab678-e2ae-5dab-94f8-df2f0b521a69
-- title:
--   GJLevi Zeta Blocks
-- statement:
--   Definitions and structural lemmas for GJLevi Zeta Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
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
namespace GroundTheory.Automorphic
namespace GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
section Orders
end Orders
section OrdDet
end OrdDet
section Blocks
def blockIndicator (b : Set.range β) (i : Fin n) : ℤ := if blockOf β i = b then 1 else 0
variable (F) in

def blockUnif (b : Set.range β) : levi F n β :=
  ⟨Cartan.diagPow F n (blockIndicator b), diagPow_mem_levi _⟩
variable (F) in

def blockOrd (b : Set.range β) (m : levi F n β) : ℤ :=
  LocalField.ord ((leviBlock F m b : GL (Fiber β b) F) : Matrix (Fiber β b) (Fiber β b) F).det
def zeroBlock (b : Set.range β) (X : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  fun i j => if blockOf β i = b then 0 else X i j
end Blocks
section LocallyConstant
variable (F n β) in

def leviIntegral : Subgroup (levi F n β) := (integralGL F n).subgroupOf (levi F n β)
end LocallyConstant
section Support
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
end Support
section Unipotent
end Unipotent
end GodementJacquet
end GroundTheory.Automorphic


