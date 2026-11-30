-- Prove2me | solution 1 for Auto.standardBumpProperties_linfConvergence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:07:12.158312+00:00
-- url     : https://prove2.me/submissions/8cea3d84-929e-4fed-84d6-2bf29baef586

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_da.hex_42.Thm_Auto_aux_standardBumpFinite_tendstoUniformly

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    Tendsto (fun n : ℕ => eLpNorm (standardBumpFinite n - standardBump) ⊤ volume)
      atTop (nhds 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · refine ⟨0, fun n hn => ?_⟩
    simp [htop]
  · have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have huniform := aux_standardBumpFinite_tendstoUniformly
    rw [Metric.tendstoUniformly_iff] at huniform
    rcases (eventually_atTop.1 (huniform ε.toReal hεreal)) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [eLpNorm_exponent_top]
    calc
      eLpNormEssSup (standardBumpFinite n - standardBump) volume ≤
          ENNReal.ofReal ε.toReal :=
        eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => by
          have hdist := hN n hn x
          rw [Real.dist_eq] at hdist
          simpa only [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm] using hdist.le)
      _ = ε := ENNReal.ofReal_toReal htop
end Auto
