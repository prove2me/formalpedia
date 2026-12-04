-- Prove2me | solution 1 for GroundTheory.LocalField.lowerIndex_lubinTateField_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:43.169714+00:00
-- url     : https://prove2.me/submissions/d6398ef2-d870-4a96-ac3f-b34e2e30d257

import Mathlib
import Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_db.hex_90.Def_GroundTheory_LocalFields_SeparableClosureValuation
import Definitions.hex_4f.hex_29.Def_GroundTheory_LocalFields_Monogenic
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Theorems.hex_09.hex_81.Thm_GroundTheory_LocalField_unitsMk_surjective
import Theorems.hex_4b.hex_bc.Thm_GroundTheory_LocalField_lowerIndex_lubinTateField
import Theorems.hex_29.hex_e5.Thm_GroundTheory_LocalField_mem_lubinTateUnitSubgroup_iff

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
open ValuativeRel IsDiscreteValuationRing GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField
theorem _root_.solution (hf : IsLubinTateSeries π f) {n : ℕ}
    (σ : lubinTateField Ω hπ hf n ≃ₐ[K] lubinTateField Ω hπ hf n) :
    σ = 1 ∨ ∃ m < n, lowerIndex K (lubinTateField Ω hπ hf n) σ = ((Nat.card 𝓀[K] ^ m : ℕ) : ℕ∞) ∧
      ∀ j, σ ∈ lubinTateUnitSubgroup hπ hf n j ↔ j ≤ m := by
  obtain ⟨u, hu⟩ := unitsMk_surjective hπ n (lubinTateGalEquiv hπ hf n σ)
  by_cases hun : u ∈ unitFiltration K n
  · left
    apply (lubinTateGalEquiv hπ hf n).injective
    rw [← hu, map_one, unitsMk_eq_one_iff hπ]
    exact hun
  right
  have hex : ∃ m, u ∉ unitFiltration K (m + 1) := by
    rcases n with _ | n
    · exact absurd (by rw [unitFiltration_zero]; trivial) hun
    · exact ⟨n, hun⟩
  classical
  set m := Nat.find hex with hm
  have hm1 : u ∉ unitFiltration K (m + 1) := Nat.find_spec hex
  have hm0 : u ∈ unitFiltration K m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, unitFiltration_zero]; trivial
    · have := Nat.find_min hex (show m - 1 < m by omega)
      rw [not_not, Nat.sub_add_cancel hpos] at this
      exact this
  have hmn : m < n := by
    by_contra h
    exact hun (unitFiltration_antitone K (by omega) hm0)
  refine ⟨m, hmn, lowerIndex_lubinTateField hπ hf hmn σ u hu.symm hm0 hm1, fun j => ?_⟩
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  constructor
  · intro hj
    by_contra hjm
    rcases le_or_gt j n with hjn | hjn
    · rw [mem_lubinTateUnitSubgroup_iff hπ hf hjn σ u hu.symm] at hj
      exact hm1 (unitFiltration_antitone K (by omega) hj)
    · have hj' : σ ∈ lubinTateUnitSubgroup hπ hf n n :=
        Subgroup.comap_mono (Subgroup.map_mono (unitFiltration_antitone K hjn.le)) hj
      rw [mem_lubinTateUnitSubgroup_iff hπ hf le_rfl σ u hu.symm] at hj'
      exact hun hj'
  · intro hjm
    rw [mem_lubinTateUnitSubgroup_iff hπ hf (by omega) σ u hu.symm]
    exact unitFiltration_antitone K hjm hm0
end GroundTheory.LocalField
