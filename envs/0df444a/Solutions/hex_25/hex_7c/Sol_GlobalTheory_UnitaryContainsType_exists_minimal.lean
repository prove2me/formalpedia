-- Prove2me | solution 1 for GlobalTheory.UnitaryContainsType.exists_minimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:25.947361+00:00
-- url     : https://prove2.me/submissions/faed03bb-72c4-4bff-b753-2be66782ebcd

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNorm
import Definitions.hex_5a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitary
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupFiniteDimensionalRepContainsHighestW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.UnitaryContainsType
namespace GlobalTheory.UnitaryContainsType
theorem _root_.solution {G V : Type} [Monoid G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (ρ : Representation ℂ G V) :
    ∃ S : Submodule ℂ V, S ≠ ⊥ ∧ (∀ g, ∀ v ∈ S, ρ g v ∈ S) ∧
      ∀ S' : Submodule ℂ V, S' ≤ S → (∀ g, ∀ v ∈ S', ρ g v ∈ S') → S' = ⊥ ∨ S' = S := by
  classical
  let P : Submodule ℂ V → Prop := fun S => S ≠ ⊥ ∧ ∀ g, ∀ v ∈ S, ρ g v ∈ S
  have hex : ∃ k, ∃ S, P S ∧ Module.finrank ℂ S = k :=
    ⟨_, ⊤, ⟨top_ne_bot, fun _ _ _ => trivial⟩, rfl⟩
  obtain ⟨S, hS, e⟩ := Nat.find_spec hex
  refine ⟨S, hS.1, hS.2, fun S' hle hst => ?_⟩
  by_cases h0 : S' = ⊥
  · exact Or.inl h0
  right
  exact Submodule.eq_of_le_of_finrank_le hle (e ▸ Nat.find_min' hex ⟨S', ⟨h0, hst⟩, rfl⟩)
end GlobalTheory.UnitaryContainsType
