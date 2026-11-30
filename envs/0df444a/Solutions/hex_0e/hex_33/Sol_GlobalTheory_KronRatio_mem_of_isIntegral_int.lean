-- Prove2me | solution 1 for GlobalTheory.KronRatio.mem_of_isIntegral_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:48:58.729398+00:00
-- url     : https://prove2.me/submissions/6d469ca6-9c04-4018-9b1f-019b38b45c99

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
import Definitions.hex_ed.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerRatioReducesToConstModValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KronRatio
open GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.KronRatio
theorem _root_.solution (V : ValuationSubring Ω) {x : Ω} (hx : IsIntegral ℤ x) : x ∈ V := by
  have h : IsIntegral V x := hx.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := Ω)).1 h
  rw [← hy]; exact y.2
end GlobalTheory.KronRatio
