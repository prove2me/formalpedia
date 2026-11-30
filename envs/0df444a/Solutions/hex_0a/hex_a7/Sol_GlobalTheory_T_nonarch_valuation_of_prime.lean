-- Prove2me | solution 1 for GlobalTheory.T.nonarch_valuation_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:44:08.094394+00:00
-- url     : https://prove2.me/submissions/8f5821b6-4072-483a-9608-c4972b790cc6

import Mathlib
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonarchValuationOfPrime
import Mathlib
import Definitions.hex_6e.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonarchValuationOfPrimeStatement
import Theorems.hex_ea.hex_64.Thm_GlobalTheory_CompanionTheory_Ggeo_map_eq_pow_count_of_ultrametric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (μ : R →*₀ ℝ) (a : R), a ≠ 0 → (∀ x, 0 ≤ μ x) → (∀ x, μ x ≤ 1) → (∀ x y, μ (x + y) ≤ max (μ x) (μ y)) → μ a < 1 → μ a ≠ 0 → ∃ (P : Ideal R) (c : ℝ), P.IsPrime ∧ P ≠ ⊥ ∧ a ∈ P ∧ 0 < c ∧ ∀ x : R, x ≠ 0 → μ x = c ^ (normalizedFactors (Ideal.span {x})).count P := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.map_eq_pow_count_of_ultrametric | exact GlobalTheory.CompanionTheory.Ggeo.map_eq_pow_count_of_ultrametric | (intros; apply GlobalTheory.CompanionTheory.Ggeo.map_eq_pow_count_of_ultrametric <;> assumption)
end _root_.GlobalTheory.T
