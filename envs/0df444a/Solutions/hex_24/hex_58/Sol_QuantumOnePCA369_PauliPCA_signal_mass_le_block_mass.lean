-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.signal_mass_le_block_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:35:42.794252+00:00
-- url     : https://prove2.me/submissions/35e5816e-c3d9-4db2-b005-e0dd1d820ff7

import Mathlib
open scoped ComplexOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.SBaux
theorem signal_mass_le {N : ℕ} (P ν : Matrix (Fin N) (Fin N) ℂ) (ψ : Fin N → ℂ) (lam : ℝ)
    (hH : Pᴴ = P) (hI : P * P = P) (hν : ν.PosSemidef) :
    lam * (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re
      ≤ (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν)).trace.re := by
  have h1 : (P * ((lam : ℂ) • vecMulVec ψ (star ψ))).trace = (lam : ℂ) * (star ψ ⬝ᵥ (P *ᵥ ψ)) := by
    rw [Matrix.mul_smul, trace_smul, mul_vecMulVec, trace_vecMulVec, smul_eq_mul, dotProduct_comm]
  have h2 : star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = star ψ ⬝ᵥ (P *ᵥ ψ) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hH, hI]
  have h3 : 0 ≤ (P * ν).trace.re := by
    have hPP : (P * ν).trace = (Pᴴ * ν * P).trace := by
      rw [hH, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace_mul_comm P (ν * P), Matrix.mul_assoc, hI]
    have hpsd : (Pᴴ * ν * P).PosSemidef := hν.conjTranspose_mul_mul_same P
    rw [hPP]
    exact (Complex.nonneg_iff.1 hpsd.trace_nonneg).1
  rw [Matrix.mul_add, trace_add, Complex.add_re, h1, h2, Complex.re_ofReal_mul]
  linarith
end QuantumOnePCA369.PauliPCA.SBaux
theorem solution :
    ∀ {N : ℕ} (P ν : Matrix (Fin N) (Fin N) ℂ) (ψ : Fin N → ℂ) (lam : ℝ), Pᴴ = P → P * P = P → ν.PosSemidef → lam * (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re ≤ (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν)).trace.re := by
  intro N P ν ψ lam hH hI hν
  exact QuantumOnePCA369.PauliPCA.SBaux.signal_mass_le P ν ψ lam hH hI hν
