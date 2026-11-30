-- Prove2me | solution 1 for GlobalTheory.T.exists_uniformizer_separable_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:36:38.138289+00:00
-- url     : https://prove2.me/submissions/31cd0cd7-ce9f-4cba-a379-1130319796bd

import Mathlib
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerSeparableReduction
import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_f0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerSeparableReductionStatement
import Theorems.hex_39.hex_34.Thm_GlobalTheory_UnramifiedGenerator_exists_ramification_and_generator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O],
    ∃ (e : ℕ) (π a : O) (u : Oˣ) (h : ℤ_[l][X]), 0 < e ∧ (l : O) = π ^ e * u ∧ h.Monic ∧
      aeval a h ∈ Ideal.span {π} ∧ e * h.natDegree = Module.finrank ℤ_[l] O ∧
      ∀ (κ : Type) [Field κ] [CharP κ l] (ψ : ℤ_[l] →+* κ), (h.map ψ).Separable ∧
        (LinearMap.charpoly (LinearMap.mulLeft ℤ_[l] a)).map ψ = (h.map ψ) ^ e := by
  first | exact @GlobalTheory.UnramifiedGenerator.exists_ramification_and_generator | exact GlobalTheory.UnramifiedGenerator.exists_ramification_and_generator | (intros; apply GlobalTheory.UnramifiedGenerator.exists_ramification_and_generator <;> assumption)
end _root_.GlobalTheory.T
