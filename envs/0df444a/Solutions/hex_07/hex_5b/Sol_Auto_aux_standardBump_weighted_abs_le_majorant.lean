-- Prove2me | solution 1 for Auto.aux_standardBump_weighted_abs_le_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:06:50.200832+00:00
-- url     : https://prove2.me/submissions/f712a22a-5ccf-4ad9-b011-c468e6909344

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f6.hex_94.Thm_Auto_aux_standardBump_abs_le_highMajorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (x : ℝ) :
    |x| ^ N * |standardBump x| ≤
      (3 * (2 : ℝ) ^ ((N + 2) * (N + 2 - 1) / 2 + 2 * (N + 2))) *
        (1 + x ^ 2)⁻¹ := by
  let d : ℝ := (1 + |x|)⁻¹
  let A : ℝ := 3 * (2 : ℝ) ^ ((N + 2) * (N + 2 - 1) / 2 + 2 * (N + 2))
  have hdecay := aux_standardBump_abs_le_highMajorant (N + 2) x
  change |standardBump x| ≤ A * d ^ (N + 2 + 1) at hdecay
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hd : 0 ≤ d := by
    dsimp [d]
    positivity
  have hratio : |x| * d ≤ 1 := by
    dsimp [d]
    have hden : 0 < 1 + |x| := by positivity
    rw [show |x| * (1 + |x|)⁻¹ = |x| / (1 + |x|) by field_simp]
    exact (div_le_one₀ hden).2 (by linarith [abs_nonneg x])
  have hratioPow : |x| ^ N * d ^ N ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (abs_nonneg x) hd) hratio
  have hthree : d ^ 3 ≤ (1 + x ^ 2)⁻¹ := by
    have hdle : d ≤ 1 := by
      dsimp [d]
      exact (inv_le_one₀ (by positivity)).2 (by linarith [abs_nonneg x])
    have hpow : d ^ 3 ≤ d ^ 2 := by
      rw [show 3 = Nat.succ 2 by norm_num, pow_succ]
      calc
        d ^ 2 * d ≤ d ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hdle (pow_nonneg hd 2)
        _ = d ^ 2 := by ring
    have hcompare : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    have hinv : ((1 + |x|) ^ 2)⁻¹ ≤ (1 + x ^ 2)⁻¹ :=
      (inv_le_inv₀ (sq_pos_of_pos (by positivity)) (by positivity)).2 hcompare
    calc
      d ^ 3 ≤ d ^ 2 := hpow
      _ = ((1 + |x|) ^ 2)⁻¹ := by
        dsimp [d]
        rw [inv_pow]
      _ ≤ (1 + x ^ 2)⁻¹ := hinv
  calc
    |x| ^ N * |standardBump x| ≤ |x| ^ N * (A * d ^ (N + 2 + 1)) :=
      mul_le_mul_of_nonneg_left hdecay (pow_nonneg (abs_nonneg x) N)
    _ = A * (|x| ^ N * d ^ N) * d ^ 3 := by
      have hpow : N + 2 + 1 = N + 3 := by omega
      rw [hpow, pow_add]
      ring
    _ ≤ A * 1 * d ^ 3 := by
      gcongr
    _ ≤ A * 1 * (1 + x ^ 2)⁻¹ := by
      gcongr
    _ = A * (1 + x ^ 2)⁻¹ := by ring
end Auto
