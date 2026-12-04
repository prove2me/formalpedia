-- Prove2me | solution 1 for GroundTheory.LocalField.mem_upperRamificationGroup_lubinTateField_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:59:53.950251+00:00
-- url     : https://prove2.me/submissions/580dc327-b895-4a34-b493-6983eb756810

import Mathlib
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units
import Theorems.hex_eb.hex_91.Thm_GroundTheory_LocalField_map_upperRamificationGroup_restrictAut
import Theorems.hex_0f.hex_ef.Thm_GroundTheory_LocalField_upperRamificationGroup_eq_bot_of_ramificationIndex_eq_one
import Theorems.hex_cc.hex_92.Thm_GroundTheory_LocalField_upperRamificationGroup_lubinTateField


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
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
variable {n : ℕ} (hn : 0 < n) {E : IntermediateField K Ω} [FiniteDimensional K E] [IsGalois K E]
  (hE : IsUnramifiedSubextension E)
include hn hE
namespace GroundTheory.LocalField
theorem _root_.solution {v : ℝ} (hv : -1 < v)
    (σ : (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω) ≃ₐ[K]
      (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω)) :
    σ ∈ upperRamificationGroup K (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω) v ↔
      restrictAut le_sup_right σ = 1 ∧
        restrictAut le_sup_left σ ∈ lubinTateUnitSubgroup hπ hf n ⌈v⌉.toNat := by
  have hT := map_upperRamificationGroup_restrictAut
    (le_sup_left : lubinTateField Ω hπ hf n ≤ lubinTateField Ω hπ hf n ⊔ E) v
  rw [upperRamificationGroup_lubinTateField] at hT
  have hEv := map_upperRamificationGroup_restrictAut
    (le_sup_right : E ≤ lubinTateField Ω hπ hf n ⊔ E) v
  rw [upperRamificationGroup_eq_bot_of_ramificationIndex_eq_one hE.ramificationIndex_eq_one hv] at hEv
  constructor
  · intro hσ
    refine ⟨?_, ?_⟩
    · have := Subgroup.mem_map_of_mem (restrictAut (le_sup_right :
        E ≤ lubinTateField Ω hπ hf n ⊔ E)) hσ
      rwa [hEv, Subgroup.mem_bot] at this
    · rw [← hT]
      exact Subgroup.mem_map_of_mem _ hσ
  · rintro ⟨h1, h2⟩
    rw [← hT] at h2
    obtain ⟨σ', hσ', he⟩ := h2
    have h1' : restrictAut (le_sup_right : E ≤ lubinTateField Ω hπ hf n ⊔ E) σ' = 1 := by
      have := Subgroup.mem_map_of_mem (restrictAut (le_sup_right :
        E ≤ lubinTateField Ω hπ hf n ⊔ E)) hσ'
      rwa [hEv, Subgroup.mem_bot] at this
    have : σ' = σ := (bijective_restrictAut_prod hπ hf hn hE).1 (Prod.ext he (h1'.trans h1.symm))
    exact this ▸ hσ'
end GroundTheory.LocalField
