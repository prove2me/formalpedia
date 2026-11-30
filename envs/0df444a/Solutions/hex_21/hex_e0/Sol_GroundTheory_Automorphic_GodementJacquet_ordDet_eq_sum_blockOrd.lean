-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.ordDet_eq_sum_blockOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:47:42.416128+00:00
-- url     : https://prove2.me/submissions/9b377548-6ffe-4fbb-a30c-f56b0f43d7ac

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_ba.hex_30.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_diagPow
import Theorems.hex_25.hex_70.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_cartan
import Theorems.hex_41.hex_63.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_mul
import Theorems.hex_19.hex_4b.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_of_mem_integralGL
import Theorems.hex_06.hex_ca.Thm_GroundTheory_Automorphic_Parabolic_exists_eq_mul_diagPow_mul_levi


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
theorem _root_.solution (m : levi F n β) :
    ordDet (m : GL (Fin n) F) = ∑ b : Set.range β, blockOrd F b m := by
  obtain ⟨μ, k₁, hk₁, k₂, hk₂, hm⟩ := exists_eq_mul_diagPow_mul_levi m.2
  rw [Finset.sum_congr rfl fun b _ => blockOrd_cartan b hk₁ hk₂ hm, hm, ordDet_mul, ordDet_mul,
    ordDet_of_mem_integralGL hk₁.2, ordDet_of_mem_integralGL hk₂.2, ordDet_diagPow, zero_add,
    add_zero]
  have e1 := Fintype.sum_equiv (Equiv.sigmaFiberEquiv (blockOf β)) (fun x => μ x.2.1) μ
    (fun _ => rfl)
  rw [← e1, Fintype.sum_sigma]
end GroundTheory.Automorphic.GodementJacquet
