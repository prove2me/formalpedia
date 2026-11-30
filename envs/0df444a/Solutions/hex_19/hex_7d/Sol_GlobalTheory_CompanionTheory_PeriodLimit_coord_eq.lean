-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PeriodLimit.coord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:40.394884+00:00
-- url     : https://prove2.me/submissions/61c107aa-db9b-45ac-893c-4f7d2e16a902

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PeriodLimit
namespace GlobalTheory.CompanionTheory.PeriodLimit
theorem _root_.solution {a g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ)
    (l : Fin a → ℂ) (v : Fin g → ℤ) (k : Fin g) :
    2 * Real.pi * Complex.I * (((T + ∑ j, (l j / (2 * Real.pi * Complex.I)) •
        (B j).map (fun x : ℤ => (x : ℂ))) *ᵥ (fun k => (v k : ℂ))) k)
      = 2 * Real.pi * Complex.I * (T *ᵥ (fun k => (v k : ℂ))) k
        + ∑ j, (((B j *ᵥ v) k : ℤ) : ℂ) * l j := by
  have h : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [add_mulVec, sum_mulVec, Pi.add_apply, mul_add, Finset.sum_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have : (((B j).map (fun x : ℤ => (x : ℂ))) *ᵥ (fun k => (v k : ℂ))) k
      = (((B j *ᵥ v) k : ℤ) : ℂ) := by
    simp [mulVec, dotProduct]
  rw [this]
  field_simp
end GlobalTheory.CompanionTheory.PeriodLimit
