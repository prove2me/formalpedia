-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_at_max
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-02T21:53:42.149393+00:00
-- url     : https://prove2.me/submissions/0e4baf85-47e8-45f3-ab36-f6c92b13c362
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Theorems.hex_81.hex_9a.Thm_OpenProblems_QEDM032_thin_prod_offline_construction

set_option exponentiation.threshold 300000

namespace OpenProblems.QEDM032

open Real

/-! ### The numerical certificate of Tomar, Section 5

The paper verifies six integer inequalities.  For the lower bound
`17843/100000 < εex` only the first three are needed:

* `f (1379/20000) < 0`,
* `b (48269/10000) (1379/20000) < 0`,
* `A (48269/10000) < log 2 / (17843/100000)`.

Each is proved by taking logarithms of an exact integer inequality. -/

lemma log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-! #### (F0) -/

theorem certF0_nat : 20000 ^ 20000 < 2 ^ 7242 * 1379 ^ 1379 * 18621 ^ 18621 := by
  decide +kernel

lemma log_certF0 :
    Real.log ((20000 ^ 20000 : ℕ) : ℝ) <
      Real.log ((2 ^ 7242 * 1379 ^ 1379 * 18621 ^ 18621 : ℕ) : ℝ) := by
  apply Real.log_lt_log
  · exact_mod_cast (by positivity : (0 : ℕ) < 20000 ^ 20000)
  · exact_mod_cast certF0_nat

lemma log_certF0' :
    20000 * Real.log 20000 <
      7242 * Real.log 2 + 1379 * Real.log 1379 + 18621 * Real.log 18621 := by
  have h := log_certF0
  have h1 : Real.log ((20000 ^ 20000 : ℕ) : ℝ) = 20000 * Real.log 20000 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h2 : Real.log ((2 ^ 7242 * 1379 ^ 1379 * 18621 ^ 18621 : ℕ) : ℝ) =
      7242 * Real.log 2 + 1379 * Real.log 1379 + 18621 * Real.log 18621 := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    ring_nf
  rwa [h1, h2] at h

lemma F0 : f (1379 / 20000) < 0 := by
  have h := log_certF0'
  have hlog1379 : Real.log ((1379 : ℝ) / 20000) = Real.log 1379 - Real.log 20000 := by
    rw [Real.log_div] <;> norm_num
  have hlog18621 : Real.log ((18621 : ℝ) / 20000) = Real.log 18621 - Real.log 20000 := by
    rw [Real.log_div] <;> norm_num
  have hsub : (1 : ℝ) - 1379 / 20000 = 18621 / 20000 := by norm_num
  unfold f H
  rw [hsub, hlog1379, hlog18621, log_four]
  nlinarith

/-! #### (B0) -/

theorem certB0_nat :
    2 ^ 2758 * 10000 ^ 20000 * 38269 ^ 76538 * 96538 ^ 96538 <
      18621 ^ 18621 * 48269 ^ 96538 * 77917 ^ 77917 := by
  decide +kernel

lemma log_certB0 :
    Real.log ((2 ^ 2758 * 10000 ^ 20000 * 38269 ^ 76538 * 96538 ^ 96538 : ℕ) : ℝ) <
      Real.log ((18621 ^ 18621 * 48269 ^ 96538 * 77917 ^ 77917 : ℕ) : ℝ) := by
  apply Real.log_lt_log
  · exact_mod_cast
      (by positivity : (0 : ℕ) < 2 ^ 2758 * 10000 ^ 20000 * 38269 ^ 76538 * 96538 ^ 96538)
  · exact_mod_cast certB0_nat

lemma log_certB0' :
    2758 * Real.log 2 + 20000 * Real.log 10000 + 76538 * Real.log 38269 +
        96538 * Real.log 96538 <
      18621 * Real.log 18621 + 96538 * Real.log 48269 + 77917 * Real.log 77917 := by
  have h := log_certB0
  have h1 : Real.log ((2 ^ 2758 * 10000 ^ 20000 * 38269 ^ 76538 * 96538 ^ 96538 : ℕ) : ℝ) =
      2758 * Real.log 2 + 20000 * Real.log 10000 + 76538 * Real.log 38269 +
        96538 * Real.log 96538 := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    ring_nf
  have h2 : Real.log ((18621 ^ 18621 * 48269 ^ 96538 * 77917 ^ 77917 : ℕ) : ℝ) =
      18621 * Real.log 18621 + 96538 * Real.log 48269 + 77917 * Real.log 77917 := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow, Real.log_pow, Real.log_pow]
    ring_nf
  rwa [h1, h2] at h

lemma B0 : b (48269 / 10000) (1379 / 20000) < 0 := by
  have h := log_certB0'
  have h1 : (1 : ℝ) - 1379 / 20000 = 18621 / 20000 := by norm_num
  have h2 : (18621 / 20000 : ℝ) / (48269 / 10000) = 18621 / 96538 := by norm_num
  have h3 : (1 : ℝ) - 18621 / 96538 = 77917 / 96538 := by norm_num
  have h5 : (1 : ℝ) / (48269 / 10000) = 10000 / 48269 := by norm_num
  have h6 : (1 : ℝ) - 10000 / 48269 = 38269 / 48269 := by norm_num
  have l1 : Real.log ((18621 : ℝ) / 96538) = Real.log 18621 - Real.log 96538 := by
    rw [Real.log_div] <;> norm_num
  have l2 : Real.log ((77917 : ℝ) / 96538) = Real.log 77917 - Real.log 96538 := by
    rw [Real.log_div] <;> norm_num
  have l3 : Real.log ((10000 : ℝ) / 48269) = Real.log 10000 - Real.log 48269 := by
    rw [Real.log_div] <;> norm_num
  have l4 : Real.log ((38269 : ℝ) / 48269) = Real.log 38269 - Real.log 48269 := by
    rw [Real.log_div] <;> norm_num
  unfold b H
  rw [h1, h2, h3, h5, h6, l1, l2, l3, l4, log_four]
  nlinarith

/-! #### (A0) -/

theorem certA0_nat :
    5 ^ 482690 * 10000 ^ 50000 * 38269 ^ 191345 < 2 ^ 943133 * 48269 ^ 241345 := by
  decide +kernel

lemma log_certA0 :
    Real.log ((5 ^ 482690 * 10000 ^ 50000 * 38269 ^ 191345 : ℕ) : ℝ) <
      Real.log ((2 ^ 943133 * 48269 ^ 241345 : ℕ) : ℝ) := by
  apply Real.log_lt_log
  · exact_mod_cast
      (by positivity : (0 : ℕ) < 5 ^ 482690 * 10000 ^ 50000 * 38269 ^ 191345)
  · exact_mod_cast certA0_nat

lemma log_certA0' :
    482690 * Real.log 5 + 50000 * Real.log 10000 + 191345 * Real.log 38269 <
      943133 * Real.log 2 + 241345 * Real.log 48269 := by
  have h := log_certA0
  have h1 : Real.log ((5 ^ 482690 * 10000 ^ 50000 * 38269 ^ 191345 : ℕ) : ℝ) =
      482690 * Real.log 5 + 50000 * Real.log 10000 + 191345 * Real.log 38269 := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow, Real.log_pow, Real.log_pow]
    ring_nf
  have h2 : Real.log ((2 ^ 943133 * 48269 ^ 241345 : ℕ) : ℝ) =
      943133 * Real.log 2 + 241345 * Real.log 48269 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow, Real.log_pow]
    ring_nf
  rwa [h1, h2] at h

lemma A0 : A (48269 / 10000) < Real.log 2 / (17843 / 100000) := by
  have h := log_certA0'
  have hA : A (48269 / 10000) < (560443 / 100000) * Real.log 2 := by
    have h5 : (1 : ℝ) / (48269 / 10000) = 10000 / 48269 := by norm_num
    have h6 : (1 : ℝ) - 10000 / 48269 = 38269 / 48269 := by norm_num
    have l1 : Real.log ((10000 : ℝ) / 48269) = Real.log 10000 - Real.log 48269 := by
      rw [Real.log_div] <;> norm_num
    have l2 : Real.log ((38269 : ℝ) / 48269) = Real.log 38269 - Real.log 48269 := by
      rw [Real.log_div] <;> norm_num
    unfold A H
    rw [h5, h6, l1, l2, log_four]
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrat : (560443 / 100000 : ℝ) < 1 / (17843 / 100000) := by norm_num
  calc A (48269 / 10000) < (560443 / 100000) * Real.log 2 := hA
    _ < (1 / (17843 / 100000)) * Real.log 2 := by nlinarith
    _ = Real.log 2 / (17843 / 100000) := by ring

end OpenProblems.QEDM032

/-! ### The reduction

The numerical certificate supplies the three hypotheses of
`thin_prod_offline_construction`.  We choose the saving exponent
`γ = min (g / (4 log 2)) ((log 2 / ε - A c) / (2 log 2))`, which is positive,
is smaller than `g / (2 log 2)`, and satisfies `A c + γ log 2 < log 2 / ε`. -/

theorem solution : OpenProblems.QEDM032.Good (17843 / 100000) := by
  have hf : OpenProblems.QEDM032.f (1379 / 20000) < 0 := OpenProblems.QEDM032.F0
  have hb : OpenProblems.QEDM032.b (48269 / 10000) (1379 / 20000) < 0 :=
    OpenProblems.QEDM032.B0
  have hA : OpenProblems.QEDM032.A (48269 / 10000) <
      Real.log 2 / (17843 / 100000) := OpenProblems.QEDM032.A0
  set g : ℝ :=
    -(max (OpenProblems.QEDM032.f (1379 / 20000))
        (OpenProblems.QEDM032.b (48269 / 10000) (1379 / 20000))) with hg
  have hgpos : 0 < g := by
    rw [hg]
    have hmax : max (OpenProblems.QEDM032.f (1379 / 20000))
        (OpenProblems.QEDM032.b (48269 / 10000) (1379 / 20000)) < 0 := max_lt hf hb
    linarith
  set d : ℝ := Real.log 2 / (17843 / 100000) - OpenProblems.QEDM032.A (48269 / 10000)
    with hd
  have hdpos : 0 < d := by
    rw [hd]
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set γ : ℝ := min (g / (4 * Real.log 2)) (d / (2 * Real.log 2)) with hγdef
  have hγ : 0 < γ := by
    rw [hγdef]
    exact lt_min (by positivity) (by positivity)
  have hγg : γ < g / (2 * Real.log 2) := by
    rw [hγdef]
    have h1 : g / (4 * Real.log 2) < g / (2 * Real.log 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact lt_of_le_of_lt (min_le_left _ _) h1
  have hγε : OpenProblems.QEDM032.A (48269 / 10000) + γ * Real.log 2 <
      Real.log 2 / (17843 / 100000) := by
    rw [hγdef]
    have h2 : min (g / (4 * Real.log 2)) (d / (2 * Real.log 2)) ≤
        d / (2 * Real.log 2) := min_le_right _ _
    have hmul : min (g / (4 * Real.log 2)) (d / (2 * Real.log 2)) * Real.log 2 ≤ d / 2 := by
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hlog2)
      calc min (g / (4 * Real.log 2)) (d / (2 * Real.log 2)) * Real.log 2
          ≤ (d / (2 * Real.log 2)) * Real.log 2 := h3
        _ = d / 2 := by
            field_simp
    have hd' : d = Real.log 2 / (17843 / 100000) -
        OpenProblems.QEDM032.A (48269 / 10000) := hd
    linarith
  exact ⟨γ, OpenProblems.QEDM032.thin_prod_offline_construction
    (ε := 17843 / 100000) (c := 48269 / 10000) (y := 1379 / 20000) (γ := γ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf hb hγ hγg hγε⟩
