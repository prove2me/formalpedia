-- Prove2me | solution 1 for ProbabilityTheory.HasGaussianLaw.charFun_toLp_prodMk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:06:55.487251+00:00
-- url     : https://prove2.me/submissions/01dbaf4e-7fb3-4021-9097-44fda8e456c2

import Theorems.hex_9e.hex_11.Thm_ProbabilityTheory_HasGaussianLaw_charFun_map_real
import Theorems.hex_9a.hex_aa.Thm_ProbabilityTheory_HasGaussianLaw_charFun_toLp_pi
import Theorems.hex_29.hex_87.Thm_ProbabilityTheory_IsGaussian_covarianceBilin_apply
import Theorems.hex_8f.hex_fc.Thm_ProbabilityTheory_covMatrix_apply_BM8fd8dc52
import Theorems.hex_01.hex_f4.Thm_ProbabilityTheory_covMatrix_map
import Theorems.hex_5b.hex_6f.Thm_ProbabilityTheory_covMatrix_mulVec
import Theorems.hex_2b.hex_07.Thm_ProbabilityTheory_covarianceBilin_apply_prod
import Theorems.hex_30.hex_0c.Thm_ProbabilityTheory_covarianceBilin_eq_dotProduct_covMatrix_mulVec
import Theorems.hex_32.hex_c0.Thm_ProbabilityTheory_dotProduct_covMatrix_mulVec
import Theorems.hex_af.hex_fe.Thm_ProbabilityTheory_isSymm_covarianceBilin
import Theorems.hex_9a.hex_ba.Thm_ProbabilityTheory_posSemidef_covMatrix
import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction



open MeasureTheory ProbabilityTheory Finset WithLp Complex
open scoped NNReal

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}



variable [Fintype ι]

theorem solution {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (ξ : WithLp 2 (ℝ × ℝ)) :
    charFun (P.map (fun ω ↦ toLp 2 (X ω, Y ω))) ξ =
      exp ((ξ.fst * P[X] + ξ.snd * P[Y]) * I -
        (ξ.fst ^ 2 * Var[X; P] +
          2 * ξ.fst * ξ.snd * cov[X, Y; P] + ξ.snd ^ 2 * Var[Y; P]) / 2) := by
  have := hXY.isProbabilityMeasure
  nth_rw 1 [(hXY.toLp_prodMk 2).isGaussian_map.charFun_eq', covarianceBilin_apply_prod]
  · simp only [id_eq, prod_inner_apply, ofLp_fst, RCLike.inner_apply, conj_trivial, mul_comm,
    ofLp_snd, ofReal_add, ofReal_mul, add_div, integral_complex_ofReal, pow_two]
    rw [mul_comm (ξ.fst : ℂ), mul_comm (ξ.snd : ℂ)]
    congrm exp (I * (?_ * _ + ?_ * _) - ?_)
    · rw [integral_map, fst_integral_withLp]
      · simp
      · exact (hXY.toLp_prodMk 2).integrable
      · fun_prop
      · exact aestronglyMeasurable_id
    · rw [integral_map, snd_integral_withLp]
      · simp
      · exact (hXY.toLp_prodMk 2).integrable
      · fun_prop
      · exact aestronglyMeasurable_id
    · ring
  · exact hXY.fst.memLp_two
  · exact hXY.snd.memLp_two
