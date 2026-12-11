-- Prove2me | solution 1 for QDriftConc.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:01:50.879599+00:00
-- url     : https://prove2.me/submissions/d1325105-e014-47eb-ac8b-7d22ed90532e

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder ENNReal Matrix.Norms.L2Operator
open MeasureTheory QDriftCompiler

namespace QDriftConc

theorem opNorm_mul_le {d : ℕ} (X Y : Op d) : opNorm (X * Y) ≤ opNorm X * opNorm Y := by
  unfold opNorm
  exact Matrix.l2_opNorm_mul X Y

theorem opNorm_add_le {d : ℕ} (X Y : Op d) : opNorm (X + Y) ≤ opNorm X + opNorm Y := by
  unfold opNorm
  exact norm_add_le X Y

theorem opNorm_nonneg {d : ℕ} (X : Op d) : 0 ≤ opNorm X := by
  unfold opNorm
  exact norm_nonneg X

set_option maxHeartbeats 800000 in
theorem opNorm_one_le {d : ℕ} : opNorm (1 : Op d) ≤ 1 := by
  have h : opNorm (1 : Op d) = ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (1 : Op d)‖ := rfl
  rw [h]
  have hid : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (1 : Op d) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)) := by
    ext x i
    simp [Matrix.toEuclideanCLM]
  rw [hid]
  exact ContinuousLinearMap.norm_id_le

theorem opNorm_pow_le_one {d : ℕ} {A : Op d} (hA : opNorm A ≤ 1) (k : ℕ) :
    opNorm (A ^ k) ≤ 1 := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact opNorm_one_le
  | succ k ih =>
    rw [pow_succ]
    calc opNorm (A ^ k * A) ≤ opNorm (A ^ k) * opNorm A := opNorm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hA (opNorm_nonneg A) (by norm_num)
      _ = 1 := one_mul 1

theorem lemma_3_6 {d : ℕ} (A B : Op d) (hA : opNorm A ≤ 1) (hB : opNorm B ≤ 1) (N : ℕ) :
    opNorm (A ^ N - B ^ N) ≤ N * opNorm (A - B) := by
  induction N with
  | zero =>
    simp only [pow_zero, sub_self]
    have h0 : opNorm (0 : Op d) = 0 := by
      unfold opNorm
      exact norm_zero
    rw [h0]
    simp
  | succ n ih =>
    have hid : A ^ (n + 1) - B ^ (n + 1) = (A ^ n - B ^ n) * A + B ^ n * (A - B) := by
      rw [pow_succ, pow_succ]
      simp only [sub_mul, mul_sub]
      abel
    rw [hid]
    refine (opNorm_add_le _ _).trans ?_
    have h2 : opNorm ((A ^ n - B ^ n) * A) ≤ opNorm (A ^ n - B ^ n) := by
      refine (opNorm_mul_le _ _).trans ?_
      have hh := mul_le_mul_of_nonneg_left hA (opNorm_nonneg (A ^ n - B ^ n))
      simpa using hh
    have h4 : opNorm (B ^ n * (A - B)) ≤ opNorm (A - B) := by
      refine (opNorm_mul_le _ _).trans ?_
      have hh := mul_le_mul_of_nonneg_right (opNorm_pow_le_one hB n) (opNorm_nonneg (A - B))
      simpa using hh
    have hs := add_le_add h2 h4
    refine hs.trans ?_
    have hcast : ((n + 1 : ℕ) : ℝ) * opNorm (A - B) = (n : ℝ) * opNorm (A - B) + opNorm (A - B) := by
      push_cast
      ring
    rw [hcast]
    exact add_le_add ih le_rfl

end QDriftConc

-- top-level wrapper matching platform formal_statement (verbatim binders)
theorem solution {d : ℕ} (A B : QDriftCompiler.Op d)
    (hA : QDriftCompiler.opNorm A ≤ 1) (hB : QDriftCompiler.opNorm B ≤ 1) (N : ℕ) :
    QDriftCompiler.opNorm (A ^ N - B ^ N) ≤ N * QDriftCompiler.opNorm (A - B) :=
  QDriftConc.lemma_3_6 A B hA hB N
