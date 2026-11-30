-- Prove2me | solution 1 for Malliavin.BrownianIteratedConstruction.brownianSymmetricMultipleIntegralRange_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:25:06.888798+00:00
-- url     : https://prove2.me/submissions/01c439a3-893e-4288-888a-60ed2a912fe4

import Definitions.hex_f2.hex_2f.Def_Malliavin_BrownianChaosHilbertSum
import Definitions.hex_bb.hex_a3.Def_Malliavin_BrownianMultipleIntegral
import Theorems.hex_d1.hex_da.Thm_Malliavin_BrownianIteratedConstruction_brownianMultipleIntegralCLM_apply
import Theorems.hex_8c.hex_fc.Thm_Malliavin_BrownianIteratedConstruction_exists_brownianMultipleIntegralCLM_eq_simplexIntegral
import Theorems.hex_1a.hex_83.Thm_Malliavin_BrownianIteratedConstruction_brownianPositiveTowerLI_single
import Theorems.hex_71.hex_e2.Thm_Malliavin_BrownianIteratedConstruction_brownianSimplexIntegralLI_apply
import Theorems.hex_e6.hex_11.Thm_Malliavin_CameronMartin_covarianceMap_apply
import Theorems.hex_22.hex_0d.Thm_Malliavin_CameronMartin_densityExponent_zero
import Theorems.hex_02.hex_55.Thm_Malliavin_CameronMartin_density_toReal
import Theorems.hex_6b.hex_2a.Thm_Malliavin_CameronMartin_density_zero
import Theorems.hex_f5.hex_7a.Thm_Malliavin_CameronMartin_expectationMap_apply
import Theorems.hex_f5.hex_ec.Thm_Malliavin_CameronMartin_inclusion_apply
import Theorems.hex_86.hex_07.Thm_Malliavin_CameronMartin_realDensity_zero
import Theorems.hex_89.hex_4e.Thm_Malliavin_CameronMartin_translated_zero
import Theorems.hex_8f.hex_d5.Thm_Malliavin_bestNaturalItoIntegrand_centeredNaturalItoIntegral
import Theorems.hex_28.hex_ac.Thm_Malliavin_centeredNaturalItoEquiv_apply
import Theorems.hex_ea.hex_fb.Thm_Malliavin_centeredNaturalItoIntegralIsometry_apply
import Theorems.hex_3c.hex_d9.Thm_Malliavin_centeredPartL2_coe
import Theorems.hex_43.hex_1f.Thm_Malliavin_centeredWienerIntegral_coe
import Theorems.hex_af.hex_0d.Thm_Malliavin_elementaryBrownianCoefficientCLM_apply
import Theorems.hex_ad.hex_c9.Thm_Malliavin_elementaryBrownianValueLinear_apply
import Theorems.hex_74.hex_a6.Thm_Malliavin_elementaryPredictableCoefficientCLM_apply
import Theorems.hex_ed.hex_87.Thm_Malliavin_expectationL2_wienerIntegral
import Theorems.hex_4d.hex_f7.Thm_Malliavin_mem_symmetricSubmodule
import Theorems.hex_c6.hex_72.Thm_Malliavin_symmetrizeL_eq_self_iff
attribute [local simp] Malliavin.BrownianIteratedConstruction.brownianPositiveTowerLI_single
attribute [local simp] Malliavin.BrownianIteratedConstruction.brownianSimplexIntegralLI_apply
attribute [local simp] Malliavin.CameronMartin.covarianceMap_apply
attribute [local simp] Malliavin.CameronMartin.densityExponent_zero
attribute [local simp] Malliavin.CameronMartin.density_toReal
attribute [local simp] Malliavin.CameronMartin.density_zero
attribute [local simp] Malliavin.CameronMartin.expectationMap_apply
attribute [local simp] Malliavin.CameronMartin.inclusion_apply
attribute [local simp] Malliavin.CameronMartin.realDensity_zero
attribute [local simp] Malliavin.CameronMartin.translated_zero
attribute [local simp] Malliavin.bestNaturalItoIntegrand_centeredNaturalItoIntegral
attribute [local simp] Malliavin.centeredNaturalItoEquiv_apply
attribute [local simp] Malliavin.centeredNaturalItoIntegralIsometry_apply
attribute [local simp] Malliavin.centeredPartL2_coe
attribute [local simp] Malliavin.centeredWienerIntegral_coe
attribute [local simp] Malliavin.elementaryBrownianCoefficientCLM_apply
attribute [local simp] Malliavin.elementaryBrownianValueLinear_apply
attribute [local simp] Malliavin.elementaryPredictableCoefficientCLM_apply
attribute [local simp] Malliavin.expectationL2_wienerIntegral
attribute [local simp] Malliavin.mem_symmetricSubmodule



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin Malliavin.BrownianIteratedConstruction
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
omit [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [BorelSpace W]
    [SecondCountableTopology W] [IsGaussian P]
namespace Malliavin.BrownianIteratedConstruction
theorem _root_.solution
    (hB : IsPreBrownianReal B P) (n : ℕ) :
    brownianSymmetricMultipleIntegralRange hB n =
      brownianMultipleIntegralRange hB n := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    refine ⟨(n.factorial : ℝ) •
      symmetrizeL ℝ (μ := nonnegativeLebesgueMeasure) n 2 f, ?_⟩
    change integralCLM hB n
      ((n.factorial : ℝ) • symmetrizeL ℝ (μ := nonnegativeLebesgueMeasure) n 2 f) =
        (n.factorial : ℝ) • integralCLM hB n
          (symmetrizeL ℝ (μ := nonnegativeLebesgueMeasure) n 2 f)
    rw [map_smul]
  · cases n with
    | zero =>
        rintro _ ⟨f, rfl⟩
        refine ⟨f, ?_⟩
        change brownianMultipleIntegralCLM hB 0 f = integralCLM hB 0 f
        rw [brownianMultipleIntegralCLM_apply]
        have hfixed :
            symmetrizeL ℝ (μ := nonnegativeLebesgueMeasure) 0 2 f = f := by
          rw [symmetrizeL_eq_self_iff]
          intro σ
          have hσ : σ = 1 := Subsingleton.elim _ _
          subst σ
          exact Filter.Eventually.of_forall fun _ => rfl
        simp only [Nat.factorial_zero, Nat.cast_one, one_smul, hfixed]
    | succ n =>
        rintro _ ⟨f, rfl⟩
        obtain ⟨g, hg⟩ := exists_brownianMultipleIntegralCLM_eq_simplexIntegral hB n
          (restrictToSimplex (n + 1) f)
        refine ⟨g, ?_⟩
        exact hg.trans rfl
end Malliavin.BrownianIteratedConstruction
