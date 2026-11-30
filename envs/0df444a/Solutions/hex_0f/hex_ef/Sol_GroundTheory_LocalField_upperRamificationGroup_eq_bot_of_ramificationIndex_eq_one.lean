-- Prove2me | solution 1 for GroundTheory.LocalField.upperRamificationGroup_eq_bot_of_ramificationIndex_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:23:06.126345+00:00
-- url     : https://prove2.me/submissions/bd051288-085f-4b85-8ca9-b82a423b6a5d

import Mathlib
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Theorems.hex_ab.hex_87.Thm_GroundTheory_LocalField_card_lowerRamificationGroup_zero
import Theorems.hex_f6.hex_61.Thm_GroundTheory_LocalField_herbrandPsi_of_nonpos
import Theorems.hex_fc.hex_81.Thm_GroundTheory_LocalField_herbrandPsi_strictMono
import Theorems.hex_e8.hex_d0.Thm_GroundTheory_LocalField_lowerRamificationGroup_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDiscreteValuationRing
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {L₁ : Type*} [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁]
  [Algebra K L₁] [ValuativeExtension K L₁] [FiniteDimensional K L₁]
  {L₂ : Type*} [Field L₂] [ValuativeRel L₂] [TopologicalSpace L₂] [IsNonarchimedeanLocalField L₂]
  [Algebra K L₂] [ValuativeExtension K L₂] [FiniteDimensional K L₂]
namespace GroundTheory.LocalField
theorem _root_.solution [IsGalois K L₁]
    (he : ramificationIndex K L₁ = 1) {v : ℝ} (hv : -1 < v) : upperRamificationGroup K L₁ v = ⊥ := by
  have h0 : lowerRamificationGroup K L₁ 0 = ⊥ :=
    Subgroup.eq_bot_of_card_eq _ (by rw [card_lowerRamificationGroup_zero, he])
  rw [eq_bot_iff, ← h0, upperRamificationGroup, lowerRamificationGroupReal]
  apply lowerRamificationGroup_antitone
  have h1 : -1 < herbrandPsi K L₁ v := by
    rw [← herbrandPsi_of_nonpos (K := K) (L := L₁) (show (-1 : ℝ) ≤ 0 by norm_num)]
    exact herbrandPsi_strictMono hv
  exact Int.le_ceil_iff.mpr (by push_cast; linarith)
end GroundTheory.LocalField
