-- Prove2me | solution 1 for Young.Hybrid.le_prod_facts
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:57.492368+00:00
-- url     : https://prove2.me/submissions/9e5d81b3-3a5b-4928-936f-d9e93928700c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Pushing `Q` or `N` up by a given factor

For `η > 0` there are constants such that, for `X = QkTN` and `1 ≤ Y ≤ X`,
`Δ(Q, k, T, N) ≪_η sup Δ(Q', k, T, N)` over `Q' ∈ [QY, QY · K X^η]`
(`youngBound_push_Q`), and likewise for `N` (`youngBound_push_N`).
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}











end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem solution {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    1 ≤ Q * k * T * N ∧ Q ≤ Q * k * T * N ∧ (k : ℝ) ≤ Q * k * T * N ∧ T ≤ Q * k * T * N ∧
      N ≤ Q * k * T * N := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ Q * k := one_le_mul_of_one_le_of_one_le hQ hk'
  have h2 : 1 ≤ Q * k * T := one_le_mul_of_one_le_of_one_le h1 hT
  refine ⟨one_le_mul_of_one_le_of_one_le h2 hN, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hk' (by linarith : (0 : ℝ) ≤ Q)]
  · nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ k)]
  · nlinarith
  · nlinarith
