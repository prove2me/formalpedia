-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.residual_noise_opnorm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:47:14.638151+00:00
-- url     : https://prove2.me/submissions/2fe885bb-008f-4813-aa0d-d4825e75ef83

import Mathlib
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.PNaux
theorem sq_le_norm_smul {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ν : A} (hν : 0 ≤ ν) : ν * ν ≤ ‖ν‖ • ν := by
  set s := CFC.sqrt ν
  have hs : s * s = ν := CFC.sqrt_mul_sqrt_self ν hν
  have hss : star s = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ν)).star_eq
  have h := CStarAlgebra.star_left_conjugate_le_norm_smul (a := s) (b := ν)
    (IsSelfAdjoint.of_nonneg hν)
  rw [hss, hs] at h
  have : s * ν * s = ν * ν := by rw [← hs]; noncomm_ring
  rwa [this] at h
theorem norm_mul_sq_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ν P : A} (hν : 0 ≤ ν) (hP : IsSelfAdjoint P) :
    ‖P * ν‖ ^ 2 ≤ ‖ν‖ * ‖P * ν * P‖ := by
  have hPs : star P = P := hP.star_eq
  have hνs : star ν = ν := (IsSelfAdjoint.of_nonneg hν).star_eq
  have h1 : ‖P * ν‖ ^ 2 = ‖P * (ν * ν) * P‖ := by
    rw [sq, ← CStarRing.norm_self_mul_star, star_mul, hPs, hνs]; noncomm_ring
  have h2 : P * (ν * ν) * P ≤ P * (‖ν‖ • ν) * P := by
    have := star_left_conjugate_le_conjugate (sq_le_norm_smul hν) P
    rwa [hPs] at this
  have h0 : 0 ≤ P * (ν * ν) * P := by
    have : P * (ν * ν) * P = (P * ν) * star (P * ν) := by
      rw [star_mul, hPs, hνs]; noncomm_ring
    rw [this]; exact mul_star_self_nonneg _
  rw [h1]
  calc ‖P * (ν * ν) * P‖ ≤ ‖P * (‖ν‖ • ν) * P‖ :=
        CStarAlgebra.norm_le_norm_of_nonneg_of_le h0 h2
    _ = ‖ν‖ * ‖P * ν * P‖ := by
        rw [mul_smul_comm, smul_mul_assoc, norm_smul, norm_norm]
theorem residual_noise_norm {d : ℕ} (ν Q : Matrix (Fin d) (Fin d) ℂ) (hν : ν.PosSemidef)
    (hQ : Q.IsHermitian) :
    ‖(1 - Q) * ν‖ ^ 2 ≤ ν.trace.re * ‖(1 - Q) * ν * (1 - Q)‖ := by
  have hP : IsSelfAdjoint (1 - Q) := by
    have : IsSelfAdjoint Q := hQ
    exact (IsSelfAdjoint.one _).sub this
  have hnt : ‖ν‖ ≤ ν.trace.re := by
    have hH : ν.IsHermitian := hν.isHermitian
    have htr : ν.trace.re = ∑ i, hH.eigenvalues i := by
      rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
    have hev : ∀ i, 0 ≤ hH.eigenvalues i := hν.eigenvalues_nonneg
    have hr : 0 ≤ ν.trace.re := by rw [htr]; exact Finset.sum_nonneg fun i _ => hev i
    rw [CStarAlgebra.norm_le_iff_le_algebraMap ν hr hν.nonneg]
    rw [le_algebraMap_iff_spectrum_le (IsSelfAdjoint.of_nonneg hν.nonneg)]
    intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [htr]
    exact Finset.single_le_sum (fun j _ => hev j) (Finset.mem_univ i)
  calc ‖(1 - Q) * ν‖ ^ 2 ≤ ‖ν‖ * ‖(1 - Q) * ν * (1 - Q)‖ := norm_mul_sq_le hν.nonneg hP
    _ ≤ ν.trace.re * ‖(1 - Q) * ν * (1 - Q)‖ :=
        mul_le_mul_of_nonneg_right hnt (norm_nonneg _)
end QuantumOnePCA369.PauliPCA.PNaux
theorem solution :
    ∀ {d : ℕ} (ν Q : Matrix (Fin d) (Fin d) ℂ), ν.PosSemidef → Q.IsHermitian → ‖(1 - Q) * ν‖ ^ 2 ≤ ν.trace.re * ‖(1 - Q) * ν * (1 - Q)‖ := by
  intro d ν Q hν hQ
  exact QuantumOnePCA369.PauliPCA.PNaux.residual_noise_norm ν Q hν hQ
