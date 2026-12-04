-- Prove2me | solution 1 for GroundTheory.LocalField.upperRamificationGroup_eq_ceil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:08:02.078206+00:00
-- url     : https://prove2.me/submissions/ff76d178-9e09-47a0-8c30-a71d6496d7e1

import Mathlib
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Theorems.hex_32.hex_8e.Thm_GroundTheory_LocalField_mem_upperRamificationGroup_lubinTateField_sup
import Theorems.hex_89.hex_35.Thm_GroundTheory_LocalField_exists_le_lubinTateField_sup
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois
import Theorems.hex_f5.hex_51.Thm_GroundTheory_LocalField_lowerRamificationGroupReal_eq_top
import Theorems.hex_eb.hex_91.Thm_GroundTheory_LocalField_map_upperRamificationGroup_restrictAut
import Theorems.hex_7c.hex_23.Thm_GroundTheory_LocalField_upperRamificationGroup_of_nonpos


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
open ValuativeRel GroundTheory.LocalField.FormalGroup GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution (v : ℝ) :
    upperRamificationGroup K L v = upperRamificationGroup K L ⌈v⌉ := by
  rcases le_or_gt v (-1) with hv | hv
  · have hc : ((⌈v⌉ : ℤ) : ℝ) ≤ -1 := by
      have : ⌈v⌉ ≤ -1 := Int.ceil_le.2 (by push_cast; exact hv)
      exact_mod_cast this
    rw [upperRamificationGroup_of_nonpos (by linarith), lowerRamificationGroupReal_eq_top hv,
      upperRamificationGroup_of_nonpos (by linarith), lowerRamificationGroupReal_eq_top hc]
  · have : IsSepClosed Ω := IsSepClosure.sep_closed K
    obtain ⟨π, hπ, k, E, hk, hE, hLM⟩ := exists_le_lubinTateField_sup L (Ω := Ω)
    have := hE.1
    have := hE.isGalois
    have hv' : -1 < ((⌈v⌉ : ℤ) : ℝ) := hv.trans_le (Int.le_ceil v)
    rw [← map_upperRamificationGroup_restrictAut hLM v,
      ← map_upperRamificationGroup_restrictAut hLM (⌈v⌉ : ℝ)]
    congr 1
    ext σ
    rw [mem_upperRamificationGroup_lubinTateField_sup hπ _ hk hE hv,
      mem_upperRamificationGroup_lubinTateField_sup hπ _ hk hE hv', Int.ceil_intCast]
end GroundTheory.LocalField
