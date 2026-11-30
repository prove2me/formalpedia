-- Prove2me | solution 1 for GroundTheory.LocalField.mem_lowerRamificationGroup_iff_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T04:49:49.475703+00:00
-- url     : https://prove2.me/submissions/f0466a8b-96b2-4f4e-8ec8-6ba22c28e2d4

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_de.hex_d3.Def_GroundTheory_LocalFields_UnitsBasic
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_fa.hex_1f.Def_GroundTheory_LocalFields_Ramification
import Theorems.hex_8f.hex_fc.Thm_GroundTheory_LocalField_mem_lowerRamificationGroup_iff
import Theorems.hex_f7.hex_cb.Thm_GroundTheory_LocalField_mem_maximalIdeal_pow_iff_normalizedValuation
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {K L}
variable (K L)
variable {K L}
namespace GroundTheory.LocalField
theorem _root_.solution {i : ℤ} {σ : L ≃ₐ[K] L} :
    σ ∈ lowerRamificationGroup K L i ↔
      ∀ x ∈ 𝒪[L], normalizedValuation L (σ x - x) ≤ WithZero.exp (-(i + 1)) := by
  rw [mem_lowerRamificationGroup_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · have := (mem_maximalIdeal_pow_iff_normalizedValuation _ _).mp (h ⟨x, hx⟩)
    have hc : ((integerAlgEquiv K L σ ⟨x, hx⟩ - ⟨x, hx⟩ : 𝒪[L]) : L) = σ x - x := rfl
    rw [hc] at this
    refine this.trans ?_
    rw [WithZero.exp_le_exp]
    omega
  · rcases le_or_gt (i + 1) 0 with hi | hi
    · have : (i + 1).toNat = 0 := by omega
      rw [this, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · rw [mem_maximalIdeal_pow_iff_normalizedValuation]
      have h' := h x x.2
      have he : ((i + 1).toNat : ℤ) = i + 1 := by omega
      rw [he]
      simpa using h'
end GroundTheory.LocalField
