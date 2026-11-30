-- Prove2me | solution 1 for SYK.logPartition_two_sided_tail_standardGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:15:17.870419+00:00
-- url     : https://prove2.me/submissions/b12afc1e-f626-44dd-b164-66036e3216f2

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
public import Theorems.hex_3b.hex_17.Thm_SYK_logPartition_lipschitz
public import Theorems.hex_54.hex_d5.Thm_SYK_GaussianConcentration_euclidean_lipschitz_gaussian_concentration

section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
namespace SYK
open GaussianConcentration
private theorem logPartition_tail_parameters
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (hβ : (β : ℝ) ≠ 0) :
    let L : ℝ := |(β : ℝ)| / Real.sqrt (P.q : ℝ)
    0 < L ∧ LipschitzWith L.toNNReal (logPartition P β M) ∧
      ∀ t : ℝ, -t ^ 2 / (2 * L ^ 2) =
        -(P.q : ℝ) * t ^ 2 / (2 * (β : ℝ) ^ 2) := by
  have hq : 0 < (P.q : ℝ) := by exact_mod_cast P.q_pos
  have hsqrt : 0 < Real.sqrt (P.q : ℝ) := Real.sqrt_pos.2 hq
  refine ⟨div_pos (abs_pos.mpr hβ) hsqrt, logPartition_lipschitz P β M, ?_⟩
  intro t
  have hq0 : (P.q : ℝ) ≠ 0 := ne_of_gt hq
  have hβ0 : (β : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  rw [div_pow, sq_abs, Real.sq_sqrt hq.le]
  field_simp
end SYK
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
open SYK
open GaussianConcentration
namespace SYK
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (hβ : (β : ℝ) ≠ 0)
    (t : ℝ) (ht : 0 < t) :
    standardGaussianMeasure P.N P.q
        {J | |logPartition P β M J -
          ∫ K, logPartition P β M K
            ∂standardGaussianMeasure P.N P.q| > t} ≤
      ENNReal.ofReal
        (2 * Real.exp
          (-(P.q : ℝ) * t ^ 2 / (2 * (β : ℝ) ^ 2))) := by
  let L : ℝ := |(β : ℝ)| / Real.sqrt (P.q : ℝ)
  obtain ⟨hL, hLip, hexponent⟩ := logPartition_tail_parameters P β M hβ
  have htail :=
    euclidean_lipschitz_gaussian_concentration
      (ι := InteractionIndex P.N P.q) (logPartition P β M) L t hL ht hLip
  rwa [hexponent t] at htail
end SYK
