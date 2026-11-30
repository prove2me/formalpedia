-- Prove2me | solution 1 for GlobalTheory.T.dvr_exists_unit_pow_eq_mul_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:10:10.073203+00:00
-- url     : https://prove2.me/submissions/96ad91a1-641c-49b9-ba1a-1bd54c0e01a9

import Mathlib
import Definitions.hex_4d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrExistsUnitPowEqMulUniformizer
import Mathlib
import Definitions.hex_f7.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrExistsUnitPowEqMulUniformizerStatement
import Theorems.hex_f7.hex_50.Thm_GlobalTheory_dvr_pow_mul_eq_unit_mul_pow_unif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T V : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra T V], Function.Injective (algebraMap T V) →
    ∀ (α : V) (ϖ u : T) (m k : ℕ), Irreducible ϖ → IsUnit u → 0 < k →
    α ^ (m * k) = algebraMap T V (u * ϖ ^ k) →
    ∃ γ : V, IsUnit γ ∧ α ^ m = γ * algebraMap T V ϖ ∧ γ ^ k = algebraMap T V u := by
  first | (exact @GlobalTheory.dvr_pow_mul_eq_unit_mul_pow_unif) | (exact GlobalTheory.dvr_pow_mul_eq_unit_mul_pow_unif) | (intros; apply GlobalTheory.dvr_pow_mul_eq_unit_mul_pow_unif  <;> assumption)
end _root_.GlobalTheory.T
