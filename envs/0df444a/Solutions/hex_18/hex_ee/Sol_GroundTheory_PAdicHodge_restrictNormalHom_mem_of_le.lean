-- Prove2me | solution 1 for GroundTheory.PAdicHodge.restrictNormalHom_mem_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:39:12.264962+00:00
-- url     : https://prove2.me/submissions/a92e8b65-712c-44f0-a56a-b7545121e999

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Theorems.hex_93.hex_14.Thm_GroundTheory_PAdicHodge_restrictAut_restrictNormalHom
import Theorems.hex_eb.hex_91.Thm_GroundTheory_LocalField_map_upperRamificationGroup_restrictAut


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel IntermediateField
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {K Ω}
namespace GroundTheory.PAdicHodge
theorem _root_.solution {M M' : FiniteGaloisIntermediateField K Ω}
    (h : (M : IntermediateField K Ω) ≤ M') {u : ℝ} {σ : Gal(Ω/K)}
    (hσ : AlgEquiv.restrictNormalHom (M' : IntermediateField K Ω) σ ∈
      upperRamificationGroup K (M' : IntermediateField K Ω) u) :
    AlgEquiv.restrictNormalHom (M : IntermediateField K Ω) σ ∈
      upperRamificationGroup K (M : IntermediateField K Ω) u := by
  rw [← map_upperRamificationGroup_restrictAut h u, ← restrictAut_restrictNormalHom h]
  exact Subgroup.mem_map_of_mem _ hσ
end GroundTheory.PAdicHodge
