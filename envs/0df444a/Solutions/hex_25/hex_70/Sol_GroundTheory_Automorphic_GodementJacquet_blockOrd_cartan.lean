-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.blockOrd_cartan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:38:37.655581+00:00
-- url     : https://prove2.me/submissions/0557d8c8-01db-425e-a4ff-8e4995ef272b

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_21.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_mul
import Theorems.hex_fe.hex_a2.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_of_mem_integralGL
import Theorems.hex_72.hex_30.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_diagPow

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
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (b : Set.range β) {m : levi F n β} {μ : Fin n → ℤ}
    {k₁ k₂ : GL (Fin n) F} (hk₁ : k₁ ∈ levi F n β ⊓ integralGL F n)
    (hk₂ : k₂ ∈ levi F n β ⊓ integralGL F n)
    (hm : (m : GL (Fin n) F) = k₁ * Cartan.diagPow F n μ * k₂) :
    blockOrd F b m = ∑ i : Fiber β b, μ i.1 := by
  have hm' : m = ⟨k₁, hk₁.1⟩ * ⟨Cartan.diagPow F n μ, diagPow_mem_levi μ⟩ * ⟨k₂, hk₂.1⟩ :=
    Subtype.ext hm
  rw [hm', blockOrd_mul, blockOrd_mul, blockOrd_of_mem_integralGL (k := ⟨k₁, hk₁.1⟩) b hk₁.2,
    blockOrd_of_mem_integralGL (k := ⟨k₂, hk₂.1⟩) b hk₂.2, blockOrd_diagPow, zero_add, add_zero]
end GroundTheory.Automorphic.GodementJacquet
