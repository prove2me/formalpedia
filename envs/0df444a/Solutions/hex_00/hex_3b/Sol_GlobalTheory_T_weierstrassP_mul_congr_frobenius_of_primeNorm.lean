-- Prove2me | solution 1 for GlobalTheory.T.weierstrassP_mul_congr_frobenius_of_primeNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:40:24.026858+00:00
-- url     : https://prove2.me/submissions/b19e794b-1c29-47f6-b494-c975b9ad3470

import Mathlib
import Definitions.hex_aa.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPMulCongrFrobeniusOfPrimeNorm
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPMulCongrFrobeniusOfPrimeNormStatement
import Theorems.hex_db.hex_4f.Thm_GlobalTheory_EisensteinCongruence_weierstrassP_mul_congr_pow_of_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : PeriodPair) (W : ValuationSubring ℂ) (α : ℂ) (p : ℕ), (2 : ℂ)⁻¹ ∈ W → (3 : ℂ)⁻¹ ∈ W → L.g₂ ∈ W → L.g₃ ∈ W → (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)⁻¹ ∈ W → p.Prime → (p : ℂ) ∈ W.nonunits → α ∈ W.nonunits → (∀ l ∈ L.lattice, α * l ∈ L.lattice) → ‖α‖ ^ 2 = p → ∃ a : ℂ, a ∈ W ∧ a⁻¹ ∈ W ∧ a ≠ 0 ∧ L.g₂ - a ^ 2 * L.g₂ ^ p ∈ W.nonunits ∧ L.g₃ - a ^ 3 * L.g₃ ^ p ∈ W.nonunits ∧ ∀ (m : ℕ) (t : ℂ), 0 < m → (m : ℂ)⁻¹ ∈ W → (m : ℂ) * t ∈ L.lattice → t ∉ L.lattice → L.weierstrassP (α * t) - a * L.weierstrassP t ^ p ∈ W.nonunits := by
  first | exact @GlobalTheory.EisensteinCongruence.weierstrassP_mul_congr_pow_of_pos | exact GlobalTheory.EisensteinCongruence.weierstrassP_mul_congr_pow_of_pos | (intros; apply GlobalTheory.EisensteinCongruence.weierstrassP_mul_congr_pow_of_pos <;> assumption)
end _root_.GlobalTheory.T
