-- Prove2me | solution 1 for Auto.aux_faaDiBruno_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:07:09.197642+00:00
-- url     : https://prove2.me/submissions/f8211cd1-4983-4dd8-8176-64268dc28d77

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_21.hex_03.Thm_Auto_derivativeEstimateForG
public import Theorems.hex_52.hex_88.Thm_Auto_aux_C_derivativeEstimateForG_nonneg
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_60.hex_fc.Thm_Auto_aux_faaDiBruno_ordered_bound
public import Theorems.hex_80.hex_44.Thm_Auto_aux_faaDiBruno_scale_tail
public import Theorems.hex_cb.hex_47.Thm_Auto_aux_faaDiBruno_scaledGaussian_bound
public import Theorems.hex_5a.hex_66.Thm_Auto_aux_faaDiBruno_scaledGaussian_range
public import Theorems.hex_be.hex_6a.Thm_Auto_aux_faaDiBruno_ordered_product_bound
public import Theorems.hex_d8.hex_28.Thm_Auto_aux_gaussian_contDiff


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : 0 < N) {nu t xi : ℝ}
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (ht : Real.sqrt 3 / 2 ≤ t) (hxi : 1 / 2 ≤ |xi|) :
    |iteratedDeriv N (fun y : ℝ => (1 - Auto.gaussian (t * y)) ^ nu - 1) xi| ≤
      C_faaDiBruno N * |xi|⁻¹ ^ 2 := by
  let H : ℝ → ℝ := fun y => (1 - y) ^ nu - 1
  let F : ℝ → ℝ := fun y => Auto.gaussian (t * y)
  let b : ℝ := bracketBump (t * xi)
  have htpos : 0 < t := by
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hRange : F xi ∈ Set.Icc (0 : ℝ) (Real.exp (-3 * Real.pi / 16)) := by
    simpa [F] using aux_faaDiBruno_scaledGaussian_range ht hxi
  have hexp : Real.exp (-3 * Real.pi / 16) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]
  have hbase : 1 - F xi ≠ 0 := ne_of_gt (sub_pos.mpr (hRange.2.trans_lt hexp))
  have hH : ContDiffAt ℝ N H (F xi) := by
    have haff : ContDiffAt ℝ N (fun y : ℝ => 1 - y) (F xi) := by fun_prop
    exact (Real.contDiffAt_rpow_const_of_ne hbase).comp _ haff |>.sub contDiffAt_const
  have hF : ContDiffAt ℝ N F xi := by
    have hlin : ContDiff ℝ N (fun y : ℝ => t * y) := by fun_prop
    have hgauss : ContDiff ℝ N Auto.gaussian :=
      aux_gaussian_contDiff.of_le (by
        exact_mod_cast (show (N : ℕ∞) ≤ ⊤ by exact le_top))
    simpa [F, Function.comp_def] using (hgauss.comp hlin).contDiffAt
  have hHbound (m : ℕ) (hm : m ≤ N) :
      |iteratedDeriv m H (F xi)| ≤ C_derivativeEstimateForG m := by
    simpa [H] using derivativeEstimateForG m hnu hRange
  have hFbound (m : ℕ) (hm : m ≤ N) :
      |iteratedDeriv m F xi| ≤
        t ^ m * C_gaussianBumpDecay m (N + 2) * b ^ (N + 2) := by
    simpa [F, b] using aux_faaDiBruno_scaledGaussian_bound N m htpos.le
  have hmain := aux_faaDiBruno_ordered_bound N F H xi hH hF
    C_derivativeEstimateForG
    (fun m => t ^ m * C_gaussianBumpDecay m (N + 2) * b ^ (N + 2))
    hHbound hFbound
  have hb0 : 0 ≤ b := by
    dsimp [b]
    rw [bracketBump]
    positivity
  have hb1 : b ≤ 1 := by
    dsimp [b]
    rw [bracketBump]
    exact (inv_le_one₀ (by positivity)).mpr (by linarith [abs_nonneg (t * xi)])
  have hterm (c : OrderedFinpartition N) :
      C_derivativeEstimateForG c.length *
          ∏ j, (t ^ c.partSize j * C_gaussianBumpDecay (c.partSize j) (N + 2) *
            b ^ (N + 2)) ≤
        (C_derivativeEstimateForG c.length *
          ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
          (t ^ N * b ^ (N + 2)) := by
    calc
      C_derivativeEstimateForG c.length *
          ∏ j, (t ^ c.partSize j * C_gaussianBumpDecay (c.partSize j) (N + 2) *
            b ^ (N + 2)) ≤
          C_derivativeEstimateForG c.length *
            ((∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
              (t ^ N * b ^ (N + 2))) :=
        mul_le_mul_of_nonneg_left
          (aux_faaDiBruno_ordered_product_bound N c t b hN htpos.le hb0 hb1)
          (aux_C_derivativeEstimateForG_nonneg c.length)
      _ = (C_derivativeEstimateForG c.length *
          ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
          (t ^ N * b ^ (N + 2)) := by ring
  have hsum :
      ∑ c : OrderedFinpartition N, C_derivativeEstimateForG c.length *
          ∏ j, (t ^ c.partSize j * C_gaussianBumpDecay (c.partSize j) (N + 2) *
            b ^ (N + 2)) ≤
        ∑ c : OrderedFinpartition N,
          (C_derivativeEstimateForG c.length *
            ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
            (t ^ N * b ^ (N + 2)) := by
    apply Finset.sum_le_sum
    intro c _
    exact hterm c
  have hsumNonneg : 0 ≤ ∑ c : OrderedFinpartition N,
      C_derivativeEstimateForG c.length *
        ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2) := by
    apply Finset.sum_nonneg
    intro c _
    apply mul_nonneg (aux_C_derivativeEstimateForG_nonneg c.length)
    apply Finset.prod_nonneg
    intro j _
    exact aux_C_gaussianBumpDecay_nonneg _ _
  have hscale : t ^ N * b ^ (N + 2) ≤ (2 : ℝ) ^ (N + 1) * |xi|⁻¹ ^ 2 := by
    simpa [b] using aux_faaDiBruno_scale_tail N ht hxi
  have hfactor :
      ∑ c : OrderedFinpartition N,
          (C_derivativeEstimateForG c.length *
            ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
            (t ^ N * b ^ (N + 2)) =
        (∑ c : OrderedFinpartition N,
          C_derivativeEstimateForG c.length *
            ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
          (t ^ N * b ^ (N + 2)) := by
    rw [Finset.sum_mul]
  rw [show (fun y : ℝ => (1 - Auto.gaussian (t * y)) ^ nu - 1) = H ∘ F by
    funext y
    rfl]
  calc
    |iteratedDeriv N (H ∘ F) xi| ≤
        ∑ c : OrderedFinpartition N, C_derivativeEstimateForG c.length *
          ∏ j, (t ^ c.partSize j * C_gaussianBumpDecay (c.partSize j) (N + 2) *
            b ^ (N + 2)) := hmain
    _ ≤ ∑ c : OrderedFinpartition N,
          (C_derivativeEstimateForG c.length *
            ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
            (t ^ N * b ^ (N + 2)) := hsum
    _ = (∑ c : OrderedFinpartition N,
          C_derivativeEstimateForG c.length *
            ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
          (t ^ N * b ^ (N + 2)) := hfactor
    _ ≤ (∑ c : OrderedFinpartition N,
          C_derivativeEstimateForG c.length *
            ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
          ((2 : ℝ) ^ (N + 1) * |xi|⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hscale hsumNonneg
    _ = C_faaDiBruno N * |xi|⁻¹ ^ 2 := by
      rw [C_faaDiBruno, if_neg (Nat.ne_of_gt hN)]
      ring
end Auto
