-- Prove2me | solution 1 for RealQT.corollary_A_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:45:06.491934+00:00
-- url     : https://prove2.me/submissions/02b69da1-3a08-4003-b775-149dea128422

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_60.hex_39.Def_RealQT_rprod
import Theorems.hex_a9.hex_f7.Thm_RealQT_proposition_A_7
import Theorems.hex_d0.hex_9f.Thm_RealQT_proposition_A_10

open scoped Kronecker Matrix ComplexOrder

open RealQT

theorem solution (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] :
    (∀ (A A' : Matrix ιA ιA ℂ) (B B' : Matrix ιB ιB ℂ),
      rprod (nGamma j A) (nGamma k B) * rprod (nGamma j A') (nGamma k B') =
        rprod (nGamma j A * nGamma j A') (nGamma k B * nGamma k B')) ∧
    (∀ (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ), A.IsHermitian → B.IsHermitian →
      (rprod (nGamma j A) (nGamma k B)).trace =
        (1 / 2 : ℝ) * (nGamma j A).trace * (nGamma k B).trace) := by
  obtain ⟨-, hmulA, -, -, -, htrA, -⟩ := proposition_A_7 j hj (ι := ιA)
  obtain ⟨-, hmulB, -, -, -, htrB, -⟩ := proposition_A_7 k hk (ι := ιB)
  obtain ⟨-, hmulAB, -, -, -, htrAB, -⟩ := proposition_A_7 (j + k) (by omega) (ι := ιA × ιB)
  constructor
  · intro A A' B B'
    rw [← proposition_A_10 j k hj hk A B, ← proposition_A_10 j k hj hk A' B', ← hmulAB,
      ← Matrix.mul_kronecker_mul, proposition_A_10 j k hj hk, hmulA, hmulB]
  · intro A B hA hB
    have hAB : (A ⊗ₖ B).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_kronecker, hA.eq, hB.eq]
    rw [← proposition_A_10 j k hj hk A B]
    have h1 := htrAB (A ⊗ₖ B) hAB
    rw [Matrix.trace_kronecker, htrA A hA, htrB B hB] at h1
    have h2 : ((nGamma j A).trace / 2) * ((nGamma k B).trace / 2) =
        (nGamma (j + k) (A ⊗ₖ B)).trace / 2 := by
      exact_mod_cast h1
    linarith
