-- Prove2me | solution 1 for GroundTheory.LocalField.map_lowerRamificationGroupReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:12:22.031713+00:00
-- url     : https://prove2.me/submissions/8f71d71b-03a1-4281-9700-c02ab08e66a5

import Mathlib
import Definitions.hex_da.hex_e7.Def_GroundTheory_LocalFields_HerbrandFunction
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Theorems.hex_66.hex_ef.Thm_GroundTheory_LocalField_mem_lowerRamificationGroupReal_of_lowerIndex_le
import Theorems.hex_34.hex_1b.Thm_GroundTheory_LocalField_exists_lowerIndex_eq_herbrandPhi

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
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L] (M : IntermediateField K L) [IsGalois K M]
namespace GroundTheory.LocalField
theorem _root_.solution (u : ℝ) :
    (lowerRamificationGroupReal K L u).map (AlgEquiv.restrictNormalHom M) =
      lowerRamificationGroupReal K M (herbrandPhi M L u) := by
  ext s
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨σ₀, -, hmax, -, -, hne⟩ := exists_lowerIndex_eq_herbrandPhi M σ
    by_cases hs : AlgEquiv.restrictNormalHom M σ = 1
    · rw [hs]
      exact one_mem _
    obtain ⟨m, k, hm, hk, hkφ⟩ := hne hs
    have hle : lowerIndex K L σ ≤ lowerIndex K L σ₀ := by
      have := hmax 1
      rwa [show σ * (1 : L ≃ₐ[M] L).restrictScalars K = σ from AlgEquiv.ext fun _ ↦ rfl] at this
    have hσ₀ := mem_lowerRamificationGroupReal_of_lowerIndex_le hσ hle
    rw [mem_lowerRamificationGroupReal_iff_of_lowerIndex_eq hm] at hσ₀
    rw [mem_lowerRamificationGroupReal_iff_of_lowerIndex_eq hk, hkφ, add_le_add_iff_right]
    exact (herbrandPhi_strictMono (K := M) (L := L)).monotone (by linarith)
  · intro hs
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) L s
    obtain ⟨σ₀, hres, -, -, -, hne⟩ := exists_lowerIndex_eq_herbrandPhi M σ
    by_cases h1 : AlgEquiv.restrictNormalHom M σ = 1
    · exact ⟨1, one_mem _, by rw [h1, map_one]⟩
    obtain ⟨m, k, hm, hk, hkφ⟩ := hne h1
    refine ⟨σ₀, ?_, hres⟩
    rw [mem_lowerRamificationGroupReal_iff_of_lowerIndex_eq hm]
    rw [mem_lowerRamificationGroupReal_iff_of_lowerIndex_eq hk, hkφ, add_le_add_iff_right,
      (herbrandPhi_strictMono (K := M) (L := L)).le_iff_le] at hs
    linarith
end GroundTheory.LocalField
