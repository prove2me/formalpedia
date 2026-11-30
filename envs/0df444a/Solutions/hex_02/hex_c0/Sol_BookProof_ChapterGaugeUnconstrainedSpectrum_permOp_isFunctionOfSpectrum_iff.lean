-- Prove2me | solution 1 for BookProof.ChapterGaugeUnconstrainedSpectrum.permOp_isFunctionOfSpectrum_iff
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T07:39:50.813046+00:00
-- url     : https://prove2.me/submissions/a1a1fc46-3424-42b3-8315-1bfac823c540

-- Generated from ChapterGaugeUnconstrainedSpectrum.lean — solution of BookProof.ChapterGaugeUnconstrainedSpectrum.permOp_isFunctionOfSpectrum_iff
import Mathlib
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Theorems.hex_e1.hex_79.Thm_BookProof_ChapterGaugeUnconstrainedSpectrum_permOp_basisVec
import Theorems.hex_f2.hex_c5.Thm_BookProof_ChapterGaugeUnconstrainedSpectrum_exists_eigenvalue_of_isFunctionOfSpectrum
open BookProof.ChapterGaugeUnconstrainedSpectrum




variable {X : Type*}

variable {X : Type*}

set_option maxHeartbeats 1000000 in
theorem solution (σ : Equiv.Perm X) :
    IsFunctionOfSpectrum (permOp σ) ↔ σ = 1 := by

  classical
  constructor
  · intro hσ
    ext y
    obtain ⟨c, hc⟩ := exists_eigenvalue_of_isFunctionOfSpectrum hσ y
    rw [permOp_basisVec] at hc
    have h := congrArg (fun f : X → ℂ => f (σ y)) hc
    simp only [basisVec, Pi.smul_apply, smul_eq_mul] at h
    by_cases hy : σ y = y
    · simpa using hy
    · rw [if_neg hy, mul_zero] at h
      exact absurd h one_ne_zero
  · rintro rfl
    refine ⟨fun _ => 1, ?_⟩
    ext f x
    show f ((1 : Equiv.Perm X).symm x) = 1 * f x
    simp [Equiv.Perm.one_def]
