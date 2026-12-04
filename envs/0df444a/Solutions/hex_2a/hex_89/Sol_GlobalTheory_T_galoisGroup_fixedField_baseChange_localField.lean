-- Prove2me | solution 1 for GlobalTheory.T.galoisGroup_fixedField_baseChange_localField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:19:50.086489+00:00
-- url     : https://prove2.me/submissions/49c82625-d676-4bb7-acd1-7e5f39cb8082

import Mathlib
import Definitions.hex_23.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisGroupFixedFieldBaseChangeLocalField
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_16.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisGroupFixedFieldBaseChangeLocalFieldStatement
import Theorems.hex_af.hex_87.Thm_GlobalTheory_PMon_Ram_baseChange_fixedField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (A : Subgroup (L ≃ₐ[K] L)), ∃ j : (L ≃ₐ[↥(IntermediateField.fixedField A)] L) →* (L ≃ₐ[K] L), Function.Injective j ∧ j.range = A ∧ (∀ σ x, j σ x = σ x) ∧ ∀ i : ℤ, lowerRamificationGroup ↥(IntermediateField.fixedField A) L i = (lowerRamificationGroup K L i).comap j := by
  first | exact @GlobalTheory.PMon.Ram.baseChange_fixedField | exact GlobalTheory.PMon.Ram.baseChange_fixedField | (intros; apply GlobalTheory.PMon.Ram.baseChange_fixedField <;> assumption)
end _root_.GlobalTheory.T
