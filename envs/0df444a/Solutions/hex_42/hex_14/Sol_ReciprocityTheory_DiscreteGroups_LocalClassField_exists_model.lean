-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:47:40.572795+00:00
-- url     : https://prove2.me/submissions/68ac7e2c-006a-477a-84ae-c85b474570c4

import Mathlib
import Definitions.hex_31.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportDefs
import Definitions.hex_05.hex_41.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportA
import Theorems.hex_0b.hex_a2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_residue_char
import Theorems.hex_36.hex_f4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finite_over_padic
import Theorems.hex_68.hex_9b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_model_of_algebra
import Theorems.hex_8c.hex_a3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_padic_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function Filter Topology
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution : ∃ (p : ℕ) (_ : Fact p.Prime), Nonempty (Model K p) := by
  obtain ⟨p, hpp, hp⟩ := exists_residue_char K
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨f, hf, -⟩ := exists_padic_hom K p hp
  let _ := f.toAlgebra
  have : FiniteDimensional ℚ_[p] K := finite_over_padic K p f hf
  have : ContinuousSMul ℚ_[p] K := continuousSMul_of_algebraMap _ _ hf
  obtain ⟨m, -⟩ := exists_model_of_algebra p K
  exact ⟨p, inferInstance, ⟨m⟩⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
