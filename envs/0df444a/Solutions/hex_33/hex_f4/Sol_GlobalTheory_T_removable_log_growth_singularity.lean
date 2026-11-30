-- Prove2me | solution 1 for GlobalTheory.T.removable_log_growth_singularity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:14:05.135408+00:00
-- url     : https://prove2.me/submissions/69519b9f-9928-4991-b14a-27e5a0e2549a

import Mathlib
import Definitions.hex_17.hex_74.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainUnitaryTriangular
import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainUnitaryTriangularStatement
import Theorems.hex_cf.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_extension_polydisc_of_log_growth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Metric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (S : Finset (Fin n)) (φ : (Fin n → ℂ) → ℂ) (ρ C : ℝ) (N : ℕ), 0 < ρ → DifferentiableOn ℂ φ {z ∈ ball (0 : Fin n → ℂ) ρ | ∀ i ∈ S, z i ≠ 0} → (∀ z ∈ ball (0 : Fin n → ℂ) ρ, (∀ i ∈ S, z i ≠ 0) → ‖φ z‖ ≤ C * (1 + ∑ i ∈ S, |Real.log ‖z i‖|) ^ N) → ∃ ψ : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ ψ (ball 0 ρ) ∧ ∀ z ∈ ball (0 : Fin n → ℂ) ρ, (∀ i ∈ S, z i ≠ 0) → ψ z = φ z := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.exists_extension_polydisc_of_log_growth | exact GlobalTheory.CompanionTheory.Ar.Flat.exists_extension_polydisc_of_log_growth | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.exists_extension_polydisc_of_log_growth <;> assumption)
end _root_.GlobalTheory.T
