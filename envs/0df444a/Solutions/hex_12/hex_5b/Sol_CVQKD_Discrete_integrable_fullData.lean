-- Prove2me | solution 1 for CVQKD.Discrete.integrable_fullData
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:31.657898+00:00
-- url     : https://prove2.me/submissions/4e972ddd-1770-40c8-a1ff-d83466084879

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_d1.hex_4e.Thm_CVQKD_Discrete_integrable_prepareMeasure

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (C : Constellation m) (M : Mixing m) (N : BlockChannel n E)
variable [SeparableSpace E]

theorem solution : Integrable (fullData C N) (sampleMeasure n m) := by
  have hi (r : Words n m) : Integrable (fun y => fullData C N (y,r)) :=
    (integrable_prepareMeasure C N r).smul (Real.pi^n)
  have hm : StronglyMeasurable (fullData C N) := by
    let f (r : Words n m) (y : Outcome n) := fullData C N (y,r)
    have hc (r : Words n m) : Continuous (f r) := by
      let ρ := N.hermitian (rankOneHermitian (opticalCoherent (sent C r)))
      have hv := (continuous_opticalDensity ρ).comp (conjugationIsometry n).continuous
      exact ((hv.const_smul (wordProb C r)).const_smul ((Real.pi^n)⁻¹)).const_smul (Real.pi^n)
    have he : fullData C N = fun z : Sample n m =>
        ∑ r, {z : Sample n m | z.2 = r}.indicator (fun z => f r z.1) z := by
      funext z
      simp [Set.indicator,f]
    rw [he]
    exact Finset.univ.stronglyMeasurable_fun_sum fun r _ =>
      ((hc r).stronglyMeasurable.comp_measurable measurable_fst).indicator
        (measurable_snd (measurableSet_singleton r))
  rw [sampleMeasure, integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top]
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  exact ⟨Filter.Eventually.of_forall hi,integrable_count_iff.mpr (hasSum_fintype _).summable⟩
