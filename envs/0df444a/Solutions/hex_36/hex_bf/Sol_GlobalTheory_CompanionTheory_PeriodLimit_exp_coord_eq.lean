-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PeriodLimit.exp_coord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:49:24.296169+00:00
-- url     : https://prove2.me/submissions/339842f9-516e-4844-99c0-a8b5d15460a7

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair
import Theorems.hex_19.hex_7d.Thm_GlobalTheory_CompanionTheory_PeriodLimit_coord_eq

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
theorem _root_.solution {a g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ)
    (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (l : Fin a → ℂ) (u v : Fin g → ℤ) (k : Fin g) :
    Complex.exp (2 * Real.pi * Complex.I * (((fun k => (u k : ℂ)) +
        (T + ∑ j, (l j / (2 * Real.pi * Complex.I)) •
        (B j).map (fun x : ℤ => (x : ℂ))) *ᵥ (fun k => (v k : ℂ))) k))
      = Complex.exp (2 * Real.pi * Complex.I * (T *ᵥ (fun k => (v k : ℂ))) k)
        * ∏ j, Complex.exp (l j) ^ ((B j *ᵥ v) k) := by
  rw [Pi.add_apply, mul_add, coord_eq, Complex.exp_add, Complex.exp_add, mul_comm _ (u k : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_sum]
  simp only [Complex.exp_int_mul]
end GlobalTheory.CompanionTheory.PeriodLimit
