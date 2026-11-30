-- Prove2me | solution 1 for Auto.aux_scaledBracketBump_scale_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:11:57.465977+00:00
-- url     : https://prove2.me/submissions/32b04324-a79a-4642-9999-f3a9e95a3b28

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) {s t A x : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) (hA : 0 ≤ A) (hAt : t ≤ A * s) :
    scaledBracketBump N s x ≤ A * scaledBracketBump N t x := by
  have _hA := hA
  have hinv : t⁻¹ ≤ s⁻¹ := (inv_le_inv₀ ht hs).2 hst
  have habs : |t⁻¹ * x| ≤ |s⁻¹ * x| := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht), abs_of_pos (inv_pos.mpr hs)]
    exact mul_le_mul_of_nonneg_right hinv (abs_nonneg x)
  have hden : 1 + |t⁻¹ * x| ≤ 1 + |s⁻¹ * x| := by
    simpa [add_comm] using add_le_add_left habs 1
  have hbase : (1 + |s⁻¹ * x|)⁻¹ ≤ (1 + |t⁻¹ * x|)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2 hden
  have hpow : (1 + |s⁻¹ * x|)⁻¹ ^ N ≤ (1 + |t⁻¹ * x|)⁻¹ ^ N :=
    pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hbase N
  have hratio : t / s ≤ A := by
    apply (div_le_iff₀ hs).2
    simpa [mul_comm] using hAt
  have hinvA : s⁻¹ ≤ A * t⁻¹ := by
    calc
      s⁻¹ = (t / s) * t⁻¹ := by field_simp [hs.ne']
      _ ≤ A * t⁻¹ := mul_le_mul_of_nonneg_right hratio (inv_nonneg.mpr ht.le)
  unfold scaledBracketBump
  calc
    s⁻¹ * (1 + |s⁻¹ * x|)⁻¹ ^ N ≤ s⁻¹ * (1 + |t⁻¹ * x|)⁻¹ ^ N :=
      mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hs.le)
    _ ≤ (A * t⁻¹) * (1 + |t⁻¹ * x|)⁻¹ ^ N :=
      mul_le_mul_of_nonneg_right hinvA (pow_nonneg (inv_nonneg.mpr (by positivity)) N)
    _ = A * (t⁻¹ * (1 + |t⁻¹ * x|)⁻¹ ^ N) := by ring
end Auto
