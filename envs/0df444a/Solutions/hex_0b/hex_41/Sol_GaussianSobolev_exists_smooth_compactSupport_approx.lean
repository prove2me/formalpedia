-- Prove2me | solution 1 for GaussianSobolev.exists_smooth_compactSupport_approx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:48:24.54029+00:00
-- url     : https://prove2.me/submissions/b8e44c70-6d6a-4fe9-95a1-d801ffe8013f

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_7b.hex_c7.Thm_GaussianSobolev_gaussianSobolevNormSq_sub_comm
import Theorems.hex_4b.hex_49.Thm_GaussianSobolev_gaussianSobolevNormSq_add_le_of_diff
import Theorems.hex_f5.hex_2f.Thm_GaussianSobolev_exists_lt_of_tendsto_nhdsWithin_right
import Theorems.hex_68.hex_67.Thm_GaussianSobolev_mollify_cutoff_smooth_compactSupport
import Theorems.hex_47.hex_cd.Thm_GaussianSobolev_smoothCutoffR_contDiff
import Theorems.hex_f0.hex_8d.Thm_GaussianSobolev_tendsto_cutoff_W12
import Theorems.hex_e5.hex_fc.Thm_GaussianSobolev_tendsto_mollify_W12


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
set_option maxHeartbeats 400000
namespace GaussianSobolev
theorem _root_.solution (f : E n → ℝ) (hf : MemW12Gaussian n f (stdGaussianE n))
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fun x => fderiv ℝ f x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      GaussianSobolevNormSq n (f - g) (stdGaussianE n) < ENNReal.ofReal (δ^2) := by
  -- Step 1: Choose R large enough that ‖f*χ_R - f‖_{W^{1,2}}² < δ²/4
  have hcutoff := tendsto_cutoff_W12 f hf
  have htarget : (0 : ℝ≥0∞) < ENNReal.ofReal (δ^2 / 4) := by
    rw [ENNReal.ofReal_pos]; positivity
  have heventually := (ENNReal.nhds_zero_basis.tendsto_right_iff.mp hcutoff) _ htarget
  obtain ⟨N, hN⟩ := heventually.exists_forall_of_atTop
  set R := max N 1
  have hR : 0 < R := lt_max_of_lt_right one_pos
  have hR_bound : GaussianSobolevNormSq n (f - f * smoothCutoffR R) (stdGaussianE n) <
      ENNReal.ofReal (δ^2 / 4) := by
    have hsym := gaussianSobolevNormSq_sub_comm (f * smoothCutoffR R) f (stdGaussianE n)
    rw [← hsym]
    exact hN R (le_max_left N 1)

  -- Step 2: Choose ε small enough that ‖mollify ε (f*χ_R) - f*χ_R‖² < δ²/4
  have hmollify := tendsto_mollify_W12 f hR hf_diff hf_grad_cont
  obtain ⟨ε, hε, hε_bound⟩ := exists_lt_of_tendsto_nhdsWithin_right hmollify htarget

  -- Step 3: Define g = mollify ε (f * smoothCutoffR R)
  set g := mollify ε (f * smoothCutoffR R)

  -- Step 4: g is smooth and has compact support
  have hf_int : LocallyIntegrable f volume := hf_diff.continuous.locallyIntegrable
  obtain ⟨hg_smooth, hg_supp⟩ := mollify_cutoff_smooth_compactSupport f hR hε hf_int

  -- Step 5: Bound the approximation error
  use g
  refine ⟨hg_smooth, hg_supp, ?_⟩

  -- Note: g - (f*χ_R) has reversed sign from hε_bound
  have hε_bound' : GaussianSobolevNormSq n (f * smoothCutoffR R - g) (stdGaussianE n) <
      ENNReal.ofReal (δ^2 / 4) := by
    rw [gaussianSobolevNormSq_sub_comm]
    convert hε_bound using 2

  have hne : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  have hχ_diff : Differentiable ℝ (smoothCutoffR R : E n → ℝ) :=
    (smoothCutoffR_contDiff hR).differentiable hne
  have hχ_cont : Continuous (fun x => fderiv ℝ (smoothCutoffR R : E n → ℝ) x) :=
    (smoothCutoffR_contDiff hR).continuous_fderiv hne
  have hfχ_diff : Differentiable ℝ (f * smoothCutoffR R) :=
    hf_diff.mul hχ_diff
  have hg_diff : Differentiable ℝ g :=
    hg_smooth.differentiable hne
  have hg_grad_cont : Continuous (fun x => fderiv ℝ g x) :=
    hg_smooth.continuous_fderiv hne

  -- f - f*χ_R = f * (1 - χ_R) is differentiable
  have h1_diff : Differentiable ℝ (f - f * smoothCutoffR R) := hf_diff.sub hfχ_diff
  have h2_diff : Differentiable ℝ (f * smoothCutoffR R - g) := hfχ_diff.sub hg_diff

  -- Continuity of gradients
  -- For product: fderiv (f * g) x = f x • fderiv g x + g x • fderiv f x
  have hfχ_cont : Continuous (fun x => fderiv ℝ (f * smoothCutoffR R) x) := by
    have heq : ∀ x, fderiv ℝ (f * smoothCutoffR R) x =
        f x • fderiv ℝ (smoothCutoffR R) x + smoothCutoffR R x • fderiv ℝ f x := by
      intro x
      exact fderiv_mul (hf_diff x) (hχ_diff x)
    have hcont : Continuous (fun x =>
        f x • fderiv ℝ (smoothCutoffR R) x + smoothCutoffR R x • fderiv ℝ f x) := by
      apply Continuous.add
      · exact hf_diff.continuous.smul hχ_cont
      · exact hχ_diff.continuous.smul hf_grad_cont
    exact hcont.congr (fun x => (heq x).symm)
  -- For difference: fderiv (f - g) x = fderiv f x - fderiv g x
  have h1_cont : Continuous (fun x => fderiv ℝ (f - f * smoothCutoffR R) x) := by
    have heq : ∀ x, fderiv ℝ (f - f * smoothCutoffR R) x =
        fderiv ℝ f x - fderiv ℝ (f * smoothCutoffR R) x := by
      intro x
      exact fderiv_sub (hf_diff x) (hfχ_diff x)
    have hcont : Continuous (fun x => fderiv ℝ f x - fderiv ℝ (f * smoothCutoffR R) x) :=
      hf_grad_cont.sub hfχ_cont
    exact hcont.congr (fun x => (heq x).symm)
  have h2_cont : Continuous (fun x => fderiv ℝ (f * smoothCutoffR R - g) x) := by
    have heq : ∀ x, fderiv ℝ (f * smoothCutoffR R - g) x =
        fderiv ℝ (f * smoothCutoffR R) x - fderiv ℝ g x := by
      intro x
      exact fderiv_sub (hfχ_diff x) (hg_diff x)
    have hcont : Continuous (fun x => fderiv ℝ (f * smoothCutoffR R) x - fderiv ℝ g x) :=
      hfχ_cont.sub hg_grad_cont
    exact hcont.congr (fun x => (heq x).symm)

  -- AE measurability
  have hf_aesm : AEStronglyMeasurable f (stdGaussianE n) := hf.1.1
  have hfχ_aesm : AEStronglyMeasurable (f * smoothCutoffR R) (stdGaussianE n) := by
    apply AEStronglyMeasurable.mul hf_aesm
    exact (smoothCutoffR_contDiff hR).continuous.aestronglyMeasurable
  have hg_aesm : AEStronglyMeasurable g (stdGaussianE n) :=
    hg_smooth.continuous.aestronglyMeasurable
  have h1_aesm : AEStronglyMeasurable (f - f * smoothCutoffR R) (stdGaussianE n) :=
    hf_aesm.sub hfχ_aesm
  have h2_aesm : AEStronglyMeasurable (f * smoothCutoffR R - g) (stdGaussianE n) :=
    hfχ_aesm.sub hg_aesm

  -- f - g = h1 + h2 where h1 = f - f*χ_R, h2 = f*χ_R - g
  have hdecomp : f - g = (f - f * smoothCutoffR R) + (f * smoothCutoffR R - g) := by
    ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring

  -- Apply triangle inequality
  have htriangle := gaussianSobolevNormSq_add_le_of_diff
    (f - f * smoothCutoffR R) (f * smoothCutoffR R - g) (stdGaussianE n)
    h1_aesm h2_aesm h1_diff h2_diff h1_cont h2_cont

  calc GaussianSobolevNormSq n (f - g) (stdGaussianE n)
      = GaussianSobolevNormSq n ((f - f * smoothCutoffR R) + (f * smoothCutoffR R - g))
          (stdGaussianE n) := by rw [hdecomp]
    _ ≤ 2 * GaussianSobolevNormSq n (f - f * smoothCutoffR R) (stdGaussianE n) +
        2 * GaussianSobolevNormSq n (f * smoothCutoffR R - g) (stdGaussianE n) := htriangle
    _ < 2 * ENNReal.ofReal (δ^2 / 4) + 2 * ENNReal.ofReal (δ^2 / 4) := by
        apply ENNReal.add_lt_add
        · exact ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hR_bound
        · exact ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hε_bound'
    _ = ENNReal.ofReal (δ^2) := by
        -- Convert 2 * ofReal (δ²/4) to ofReal (2 * δ²/4) = ofReal (δ²/2)
        have h1 : (2 : ℝ≥0∞) * ENNReal.ofReal (δ^2 / 4) = ENNReal.ofReal (2 * (δ^2 / 4)) := by
          rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
end GaussianSobolev
