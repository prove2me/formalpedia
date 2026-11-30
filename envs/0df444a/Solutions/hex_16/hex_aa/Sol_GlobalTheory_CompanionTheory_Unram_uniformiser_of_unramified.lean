-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unram.uniformiser_of_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:30:14.675132+00:00
-- url     : https://prove2.me/submissions/0a6f67b2-7bc3-41a6-bc7a-0abbe6b6fbf4

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_e3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartB
import Theorems.hex_c5.hex_51.Thm_GlobalTheory_CompanionTheory_Unram_lt_one_of_mem_maximal
import Theorems.hex_f1.hex_1c.Thm_GlobalTheory_CompanionTheory_Unram_val_le_iff
import Theorems.hex_90.hex_fd.Thm_GroundTheory_LocalField_maximalIdeal_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unram
variable (k E : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E]
variable {k E}
namespace GlobalTheory.CompanionTheory.Unram
theorem _root_.solution (hU : IsUnramifiedLoc k E) :
    ∃ π : k, IsUniformiser π ∧ IsUniformiser (algebraMap k E π) := by
  obtain ⟨π, hπ1, hπ2⟩ := hU
  have hk1 : ∀ x : k, valuation k x < 1 ↔ valuation E (algebraMap k E x) < 1 := by
    intro x
    have h := val_le_iff (E := E) (1 : k) x
    simp only [map_one] at h
    rw [← not_le, ← not_le, h]
  have hne : π ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (GroundTheory.LocalField.maximalIdeal_ne_bot E)
    have hlt := lt_one_of_mem_maximal E y hy
    have h0 := hπ2 _ hlt
    rw [map_zero, map_zero] at h0
    exact hy0 (Subtype.ext ((Valuation.zero_iff _).mp (le_antisymm h0 zero_le')))
  refine ⟨π, ⟨(hk1 π).mpr hπ1, hne, ?_⟩, ⟨hπ1, (map_ne_zero _).mpr hne, hπ2⟩⟩
  intro x hx
  exact (val_le_iff x π).mpr (hπ2 _ ((hk1 x).mp hx))
end GlobalTheory.CompanionTheory.Unram
