-- Prove2me | Definitions.hex_3f.hex_a8.Def_OAIQ534HG011
-- name    : OAIQ534HG011
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:59:41.809128+00:00
-- url     : https://prove2.me/theorems/3fa86d20-108d-59c4-98b4-3a6b04c31777
-- title:
--   Definitions bundle OAIQ534HG011 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 74 declarations of OpenAI's Lean: 20 definitions, 2 instances and 52 theorems. The definitions and types are `OAI.HarmonicCounterexample.Construction.Stream.harmonic`, `OAI.HarmonicCounterexample.Construction.Stream.initialOperator`, `OAI.HarmonicCounterexample.Construction.Stream.initialPolynomial`, `OAI.HarmonicCounterexample.Construction.Stream.metric`, `OAI.HarmonicCounterexample.Construction.Stream.orbitOperator`, `OAI.HarmonicCounterexample.Construction.Stream.trajectory`, `OAI.HarmonicCounterexample.Construction.Stream.virtualTransfer`, `OAI.HarmonicCounterexample.Construction.constructedStream`, `OAI.HarmonicCounterexample.Construction.controlScale`, `OAI.HarmonicCounterexample.Construction.cyclePermutation`, `OAI.HarmonicCounterexample.Construction.cycleTarget`, `OAI.HarmonicCounterexample.Construction.familyEmbedding`, `OAI.HarmonicCounterexample.Construction.lambda`, `OAI.HarmonicCounterexample.Construction.meanRoot`, `OAI.HarmonicCounterexample.Construction.root`, `OAI.HarmonicCounterexample.Construction.selected`, `OAI.HarmonicCounterexample.Construction.selectedBasis`, `OAI.HarmonicCounterexample.Construction.selectedIndex`, `OAI.HarmonicCounterexample.Construction.selectionEquiv`, `OAI.HarmonicCounterexample.Control.cartesianGenerator`.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: [`HarmonicGrowth_Angular`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Angular.lean), [`HarmonicGrowth_Growth`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Growth.lean), [`HarmonicGrowth_HopfSpectrum`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/HopfSpectrum.lean), [`HarmonicGrowth_Main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Main.lean), [`HarmonicGrowth_PolarGeometry`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/PolarGeometry.lean), [`HarmonicGrowth_Profiles`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Profiles.lean), [`HarmonicGrowth_Realization`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Realization.lean), [`HarmonicGrowth_SpectralSelection`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/SpectralSelection.lean), [`HarmonicGrowth_StreamData`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/StreamData.lean).
--
--   **Imports.** It imports the published bundle `Def_HarmonicDimensionComparison`; the bundles `OAIQ534HG009` and `OAIQ534HG010` of this split; the published statements `OAI.HarmonicCounterexample.Construction.selectionCount_surplus`, `OAI.HarmonicCounterexample.Control.harmonic_simultaneous_actual_real` and `OAI.HarmonicCounterexample.LinearODE.global_actual_transmission`.
--
--   **Imported by** (directly, in this split): the proof of `OAI.HarmonicCounterexample.main`.
-- source:
--   OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 361; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Geometry at commit 3344da5

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Definitions.hex_5d.hex_aa.Def_HarmonicDimensionComparison
import Definitions.hex_98.hex_ca.Def_OAIQ534HG009
import Definitions.hex_93.hex_0a.Def_OAIQ534HG010
import Theorems.hex_9c.hex_37.Thm_OAI_HarmonicCounterexample_Construction_selectionCount_surplus
import Theorems.hex_01.hex_64.Thm_OAI_HarmonicCounterexample_Control_harmonic_simultaneous_actual_real
import Theorems.hex_d3.hex_2e.Thm_OAI_HarmonicCounterexample_LinearODE_global_actual_transmission

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Angular
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.biHarmonic_finite _root_.OAI.HarmonicCounterexample.ComplexAngular.biSpace_finite _root_.OAI.HarmonicCounterexample.Construction.Stream.instNeZeroNatNCSWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial ComplexAngular Berger Berger.ComplexStructure ComplexStarModule
open scoped BigOperators

lemma restrictReal_harmonicField_val (l : ℕ) (J : ComplexStructure (Fin 8 ⊕ Fin 8))
    (P : realHarmonicSpace l) :
    (RealForm.restrictReal (harmonicField l J) P).val=
      harmonicField l J P.val := by
  have hs : IsSelfAdjoint (harmonicField l J P.val) := by
    change star _ = _
    rw [← harmonicField_star,P.property]
  exact hs.coe_realPart

lemma realCartesian_rotation (l : ℕ) (J : ComplexStructure (Fin 8 ⊕ Fin 8))
    (P : realHarmonicSpace l) :
    realCartesianHarmonic l (RealForm.restrictReal (harmonicField l J) P)=
      Angular.rotation (J.reindex finSumFinEquiv.symm) l (realCartesianHarmonic l P) := by
  apply Subtype.ext
  apply (MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective)
  rw [ofReal_realCartesianHarmonic]
  change cartesianChange _=MvPolynomial.map Complex.ofRealHom
    (Angular.polynomialRotation (J.reindex finSumFinEquiv.symm).matrix (realCartesianHarmonic l P).val)
  rw [restrictReal_harmonicField_val,rotation_eq_field,linearField_map,
    ofReal_realCartesianHarmonic]
  exact cartesianChange_field J P.val.val
end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Profiles
attribute [-instance] _root_.OAI.HarmonicCounterexample.Angular.harmonicInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.homogeneous_finite _root_.OAI.HarmonicCounterexample.Angular.polynomialInnerProductSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialNormedAddCommGroup _root_.OAI.HarmonicCounterexample.Angular.polynomialTopologicalSpace _root_.OAI.HarmonicCounterexample.Angular.polynomialUniformSpace _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff

namespace HarmonicCounterexample.Scale

lemma profile_le_one {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) : profile μ t ≤ 1 := by
  apply Real.exp_le_one_iff.2
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hμ) (primitive_nonneg t)

end HarmonicCounterexample.Scale

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff

namespace HarmonicCounterexample.Scale

lemma slope_initial_deriv {t : ℝ} (ht : t ≤ 2) (μ : ℝ) : deriv (slope μ) t = 0 := by
  have he : slope μ =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [eventually_lt_nhds (show t < 5/2 by linarith)] with u hu
    simp only [slope, weight_zero hu.le, mul_zero]
  rw [he.deriv_eq, deriv_const]

/-- The exact concavity estimate used on the whole initial round region,
not merely the limiting tail. -/
theorem radial_concavity {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1/4) (t : ℝ) :
    slope μ t + deriv (slope μ) t + slope μ t ^ 2 ≤ 0 := by
  by_cases ht : t ≤ 2
  · rw [slope_initial_deriv ht, slope, weight_zero (by linarith)]
    norm_num
  · have ht' : 2 < t := lt_of_not_ge ht
    have hb := slope_lower hμ hμ1 t
    have hb0 := slope_nonpos hμ t
    have hd := slope_deriv_bound hμ ht'
    have hden : 0 < 4*(1+t) := by linarith
    have hquot : (5:ℝ)/(4*(1+t)) ≤ 5/12 := by
      apply (div_le_div_iff₀ hden (by norm_num : (0:ℝ)<12)).2
      nlinarith
    have hfac : 0 ≤ 1 - (5:ℝ)/(4*(1+t)) + slope μ t := by linarith
    have hm := mul_nonpos_of_nonpos_of_nonneg hb0 hfac
    simp only [neg_div] at hd
    nlinarith

end HarmonicCounterexample.Scale

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Pulses
open Schedule
open scoped ContDiff

lemma ramp_derivatives_bounded :
    ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧
      (∀ t, |deriv ramp t| ≤ B1) ∧ (∀ t, |deriv (deriv ramp) t| ≤ B2) := by
  obtain ⟨B1, hB1, hb1⟩ := bounded_of_zero_outside (ramp_smooth.continuous_deriv (by simp))
    (fun t ht => by obtain ⟨c, hc⟩ := ramp_locally_constant ht; rw [hc.deriv_eq, deriv_const])
  obtain ⟨B2, hB2, hb2⟩ := bounded_of_zero_outside
    ((contDiff_infty_iff_deriv.1 ramp_smooth).2.continuous_deriv (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (fun t ht => by obtain ⟨c, hc⟩ := ramp_locally_constant ht; rw [hc.deriv.deriv_eq]; simp)
  exact ⟨B1, B2, hB1, hB2, hb1, hb2⟩

end HarmonicCounterexample.Pulses

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Pulses
open Schedule
open scoped ContDiff

lemma logSlope_smooth {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (hp : ∀ t, 0 < q t) :
    ContDiff ℝ ∞ (logSlope q) := by
  exact (contDiff_infty_iff_deriv.1 hq).2.div (contDiff_const.mul hq)
    (fun t => mul_ne_zero (by norm_num) (hp t).ne')

end HarmonicCounterexample.Pulses

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_StreamData
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.biHarmonic_finite _root_.OAI.HarmonicCounterexample.ComplexAngular.biSpace_finite _root_.OAI.HarmonicCounterexample.Construction.Stream.instNeZeroNatNCSWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open scoped Topology ContDiff
variable {κ : Type*} (w : PhysicalWord κ)

/-- All three profile jet constants are selected before histories. -/
theorem PhysicalWord.scalar_uniform_bounds : ∃ M C1 C2 : ℝ,
    0 ≤ M ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
    ∀ s : ℕ → Fin w.n → ℝ,(∀ j,s j ∈ w.admissible) → ∀ j t,
      |unitPacketScalar (s j) t| ≤ M ∧
      |deriv (unitPacketScalar (s j)) t| ≤ C1 ∧
      |deriv (deriv (unitPacketScalar (s j))) t| ≤ C2 := by
  obtain ⟨U,hU,ha⟩ := w.admissible_uniform_bound
  obtain ⟨C,hC,hb⟩ := unitPacketScalar_uniform_bound w.n
  obtain ⟨D,hD,hd⟩ := scalarPacket_two_uniform_bound w.n
  refine ⟨C*U,C*U,D*U,mul_nonneg hC hU,mul_nonneg hC hU,mul_nonneg hD hU,fun s hs j t => ?_⟩
  have h := hb (s j) U hU (ha _ (hs j)) t
  rw [scalarPacket_deriv_eq]
  exact ⟨h.1,h.2,hd (s j) U hU (ha _ (hs j)) t⟩
end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open scoped Topology ContDiff
variable {κ : Type*} (w : PhysicalWord κ)

/-- The complete global profile has uniform jet budgets selected before every
history and before the late starting index. -/
theorem PhysicalWord.profile_uniform_bounds (qstar : ℝ) : ∃ M C1 C2 : ℝ,
    0 ≤ M ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
    ∀ s : ℕ → Fin w.n → ℝ,(∀ j,s j ∈ w.admissible) →
      (∀ j t,|unitPacketScalar (s j) t| ≤ M) ∧
      ∀ j0 j,j0 ≤ j → ∀ t ∈ Icc (time j) (time (j+1)),
        |deriv (scalar s qstar j0) t| ≤ C1/pulse j ∧
        |deriv (deriv (scalar s qstar j0)) t| ≤ C2/pulse j^2 := by
  obtain ⟨M,D1,D2,hM,hD1,hD2,hb⟩ := w.scalar_uniform_bounds
  obtain ⟨B1,B2,hB1,hB2,hb1,hb2⟩ := ramp_derivatives_bounded
  refine ⟨M,D1+2*|qstar-1| *B1,D2+2*|qstar-1| *B2,hM,
    add_nonneg hD1 (by positivity),add_nonneg hD2 (by positivity),fun s hs => ?_⟩
  refine ⟨fun j t => (hb s hs j t).1,fun j0 j hj t ht => ?_⟩
  change |deriv (profile (fun j => unitPacketScalar (s j)) qstar j0) t| ≤ _ ∧
    |deriv (deriv (profile (fun j => unitPacketScalar (s j)) qstar j0)) t| ≤ _
  rw [profile_deriv_period (fun j => scalarPacket_smooth (s j))
      (fun j _ h => scalarPacket_zero_before (s j) h) (fun j _ h => scalarPacket_zero_after (s j) h) hj ht,
    profile_deriv_two_period (fun j => scalarPacket_smooth (s j))
      (fun j _ h => scalarPacket_zero_before (s j) h) (fun j _ h => scalarPacket_zero_after (s j) h) hj ht]
  exact ⟨increment_deriv_bound (fun j => scalarPacket_smooth (s j))
      (fun j t => (hb s hs j t).2.1) hb1 qstar j t,
    increment_deriv_two_bound (fun j => scalarPacket_smooth (s j))
      (fun j t => (hb s hs j t).2.2) hb2 qstar j t⟩

lemma PhysicalWord.scalar_positive_threshold {qstar : ℝ} (hq : 1 ≤ qstar) :
    ∃ J : ℕ,∀ j0,J ≤ j0 → ∀ s : ℕ → Fin w.n → ℝ,
      (∀ j,s j ∈ w.admissible) → ∀ t,1/2 ≤ scalar s qstar j0 t ∧
        scalar s qstar j0 t ≤ qstar+1/2 := by
  obtain ⟨M,D1,D2,hM,hD1,hD2,hb⟩ := w.scalar_uniform_bounds
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (pulse_atTop_limit.eventually_ge_atTop (2*M))
  refine ⟨J,fun j0 hj0 s hs t => ?_⟩
  by_cases ht : t ≤ time j0
  · rw [scalar_initial s ht];constructor <;> linarith
  · obtain ⟨j,hj,hlo,hhi⟩ := GlobalGrowth.grid_bracket time_atTop j0 (le_of_not_ge ht)
    have h := profile_bounds_on_period (fun j _ ht => scalarPacket_zero_before (s j) ht)
      (fun j _ ht => scalarPacket_zero_after (s j) ht) (fun j u => (hb s hs j u).1) hq hj hlo hhi
    change 1-M/pulse j ≤ scalar s qstar j0 t ∧ scalar s qstar j0 t ≤ qstar+M/pulse j at h
    have hq : M/pulse j ≤ 1/2 := (div_le_iff₀ (pulse_pos j)).2 (by linarith [hJ j (hj0.trans hj)])
    constructor <;> linarith

/-- One geometric threshold, before the subsequently tuned infinite stream,
absorbs the radial and BOTH tangent curvature costs on EVERY active period. -/
theorem PhysicalWord.curvature_threshold {m a μ qstar : ℝ}
    (hm : 1 ≤ m) (hμ : 0 < μ) (hμ1 : μ ≤ 1/4) (hqstar : 1 ≤ qstar)
    (ha : Tendsto (Scale.profile μ) atTop (𝓝 a))
    (hH : ∀ q ∈ Icc 1 qstar,0 < m+1-2*q-(m-1)*a^2*q^(-1/m))
    (hV : ∀ q ∈ Icc 1 qstar,0 < (m-1)*q*(q-a^2*q^(-1/m))) :
    ∃ J : ℕ,∀ j0,J ≤ j0 → ∀ s : ℕ → Fin w.n → ℝ,
      (∀ j,s j ∈ w.admissible) →
      (∀ t,1/2 ≤ scalar s qstar j0 t ∧ scalar s qstar j0 t ≤ qstar+1/2) ∧
      ∀ j,j0 ≤ j → ∀ t ∈ Icc (time j) (time (j+1)),
        let q := scalar s qstar j0
        let v := logSlope q
        0 ≤ Berger.radialRicciNumerator (m+1)
          (Scale.slope μ t-v t/m) (v t)
          (deriv (Scale.slope μ) t-deriv v t/m) (deriv v t) ∧
        0 < Berger.horizontalRicciNumerator (m+1)
          ((Scale.profile μ t)^2*(q t)^(-1/m)) (q t)
          (Scale.slope μ t-v t/m) (v t) (deriv (Scale.slope μ) t-deriv v t/m) ∧
        0 < Berger.verticalRicciNumerator (m+1)
          ((Scale.profile μ t)^2*(q t)^(-1/m)) (q t)
          (Scale.slope μ t-v t/m) (v t)
          (deriv (Scale.slope μ) t-deriv v t/m) (deriv v t) := by
  obtain ⟨M,C1,C2,hM,hC1,hC2,hb⟩ := w.profile_uniform_bounds qstar
  obtain ⟨J0,hJ0⟩ := w.scalar_positive_threshold hqstar
  obtain ⟨J1,hJ1⟩ := Berger.radialRicci_of_pulse_budget (C:=C1) hm hμ hμ1
  obtain ⟨J2,hJ2⟩ := Berger.tangentRicci_of_pulse_budget (C1:=C1) (C2:=C2) hM hqstar ha hH hV
  refine ⟨max J0 (max J1 J2),fun j0 hj0 s hs => ?_⟩
  have hj00 : J0 ≤ j0 := (le_max_left _ _).trans hj0
  have hj01 : J1 ≤ j0 := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hj0
  have hj02 : J2 ≤ j0 := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hj0
  refine ⟨hJ0 j0 hj00 s hs,fun j hj t ht => ?_⟩
  have hd := (hb s hs).2 j0 j hj t ht
  have hq := (hJ0 j0 hj00 s hs t).1
  have hv := profile_bounds_on_period (fun j _ h => scalarPacket_zero_before (s j) h)
    (fun j _ h => scalarPacket_zero_after (s j) h) (hb s hs).1 hqstar hj ht.1 ht.2
  exact ⟨hJ1 j (hj01.trans hj) _ t hq hd.1 ht,
    hJ2 j (hj02.trans hj) _ t (scalar_smooth s qstar j0) hq hv.1 hv.2 hd.1 hd.2 ht.1⟩
end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter
open scoped Topology

lemma static_horizontal (q : ℝ) (hq : q ∈ Set.Icc 1 qstar) :
    0 < 15+1-2*q-(15-1)*a^2*q^(-1/15:ℝ) := by
  apply Berger.static_horizontal_margin (by norm_num : (1:ℝ)<15) a_square_lt_one hq
  rw [a_square]
  have hp : qstar^(1/15:ℝ)*qstar^(-1/15:ℝ)=1 := by
    rw [← Real.rpow_add qstar_pos]
    norm_num
  calc
    _ = 15+1-2*qstar-(15-1)*(99853/100000:ℝ)*
      (qstar^(1/15:ℝ)*qstar^(-1/15:ℝ)) := by ring
    _ > 0 := by rw [hp];norm_num [qstar]

lemma static_vertical (q : ℝ) (hq : q ∈ Set.Icc 1 qstar) :
    0 < (15-1)*q*(q-a^2*q^(-1/15:ℝ)) :=
  Berger.static_vertical_margin (by norm_num) a_square_lt_one hq.1

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Control
open Module RealForm ComplexAngular Berger ComplexStarModule
attribute [local instance 100] LieRing.ofAssociativeRing

lemma restrictReal_traceFree_square (l:ℕ) (J:ComplexStructure (Fin 8⊕Fin 8)) (c:ℝ) :
    restrictReal ((c:ℂ) • traceFreeEnd (harmonicField l J*harmonicField l J))=
      c • traceFreeEnd (restrictReal (harmonicField l J)*restrictReal (harmonicField l J)) := by
  apply complexify_injective
  rw [complexify_restrictReal _ (harmonicEnd_star_of_conj _ (harmonic_weighted_generator_real l c J))]
  change _=complexifyLinear (c • traceFreeEnd (_*_))
  rw [map_smul]
  change _=c • complexify (traceFreeEnd (_*_))
  rw [complexify_traceFree,complexify_mul,
    complexify_restrictReal _ (harmonicField_star l J)]
  rfl

lemma cartesian_conj_rotation (l:ℕ) (J:ComplexStructure (Fin 8⊕Fin 8)) :
    (realCartesianHarmonic l).conj (restrictReal (harmonicField l J))=
      Angular.rotation (J.reindex finSumFinEquiv.symm) l := by
  apply LinearMap.ext;intro P
  change realCartesianHarmonic l (restrictReal (harmonicField l J) ((realCartesianHarmonic l).symm P))=_
  rw [realCartesian_rotation,LinearEquiv.apply_symm_apply]

/-- Actual Cartesian generators share the original real-form simultaneous control. -/
def cartesianGenerator (L:ℕ) (c:Fin L→ℝ) (J:ComplexStructure (Fin 8⊕Fin 8)) :
    ∀l:Fin L,Module.End ℝ (Angular.harmonicPolynomials 16 (l.val+2)) := fun l=>
      c l • traceFreeEnd (Angular.rotation (J.reindex finSumFinEquiv.symm) (l.val+2)*
        Angular.rotation (J.reindex finSumFinEquiv.symm) (l.val+2))

lemma cartesian_generator_eq (L:ℕ) (c:Fin L→ℝ) (J:ComplexStructure (Fin 8⊕Fin 8)) :
    cartesianTupleEquiv L (realHarmonicTupleGenerator L c J)=cartesianGenerator L c J := by
  funext l
  rw [cartesianTupleEquiv_apply]
  change (realCartesianHarmonic (l.val+2)).conj (restrictReal (_ • traceFreeEnd (_*_)))=_
  rw [restrictReal_traceFree_square,map_smul,conj_traceFree,conj_mul]
  change _=c l • traceFreeEnd (_*_)
  rw [cartesian_conj_rotation]

 theorem cartesian_simultaneous (L:ℕ) (c:Fin L→ℝ) (hc:∀l,c l≠0)
    {X:∀l:Fin L,Module.End ℝ (Angular.harmonicPolynomials 16 (l.val+2))}
    (hX:∀l,LinearMap.trace ℝ _ (X l)=0) :
    X∈LieSubalgebra.lieSpan ℝ _ (Set.range (cartesianGenerator L c)) := by
  have ht (l:Fin L) : LinearMap.trace ℝ _ ((cartesianTupleEquiv L).symm X l)=0 := by
    change LinearMap.trace ℝ _ ((realCartesianHarmonic (l.val+2)).symm.conj (X l))=0
    rw [LinearMap.trace_conj',hX l]
  have h := harmonic_simultaneous_actual_real L c hc ht
  have hm : X ∈ (LieSubalgebra.lieSpan ℝ _ (Set.range (realHarmonicTupleGenerator L c))).map
      (cartesianTupleEquiv L).toLieHom :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨(cartesianTupleEquiv L).symm X,h,(cartesianTupleEquiv L).apply_symm_apply X⟩
  rw [LieSubalgebra.map_lieSpan] at hm
  have he : (cartesianTupleEquiv L).toLieHom '' Set.range (realHarmonicTupleGenerator L c)=
      Set.range (cartesianGenerator L c) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext (cartesian_generator_eq L c))
  rw [he] at hm
  exact hm
end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Berger Angular LinearODE Control ComplexAngular
open scoped InnerProductSpace

instance indexNontrivial (l:ℕ) : Nontrivial (Index l) := Fin.nontrivial_iff_two_le.mpr (dim_ge_two l)

lemma basis_eigen (l:ℕ) (i:Index l) : Dround l (basis l i)=d0 l i • basis l i := by
  with_reducible exact (spectrum l).eigen i

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular LinearODE Control Berger
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped BigOperators

lemma traceFree_D (l:ℕ) (J:CS) :
    traceFreeEnd (D l J).toLinearMap=(B l/15) • (1:Module.End ℝ (H l))+(D l J).toLinearMap := by
  change (D l J).toLinearMap-(LinearMap.trace ℝ (H l) (D l J).toLinearMap/
    (Module.finrank ℝ (H l):ℝ)) • 1=_
  rw [D_trace,mul_div_cancel_right₀ _ (rank_ne l)]
  module

lemma traceFree_D_trace (l:ℕ) (J:CS) :
    LinearMap.trace ℝ (H l) (traceFreeEnd (D l J).toLinearMap)=0 := by
  rw [traceFree_D,map_add,map_smul,LinearMap.trace_one,D_trace]
  simp only [smul_eq_mul]
  ring

def controlScale (L:ℕ) (l:Fin L) : ℝ := beta/(14+2*theta l.val)
lemma controlScale_ne (L:ℕ) (l:Fin L) : controlScale L l≠0 :=
  div_ne_zero beta_pos.ne' (by have := theta_pos l.val;linarith)

lemma slow_toLinearMap (l:ℕ) (J:CS) :
    (bergerSlowGenerator (1/15) (B l) beta 14 (theta l) 1 (D l J)).toLinearMap=
      (beta/(14+2*theta l)) • traceFreeEnd (D l J).toLinearMap := by
  rw [traceFree_D]
  have h := LinearODE.slow_linearMap (1/15) (B l) beta 14 (theta l) (D l J)
  norm_num only [one_div_mul_eq_div] at h
  with_reducible exact h

lemma generator_eq (L:ℕ) : (system L).generator=
    fun J=>matrixTupleEquiv (fun l:Fin L=>(basis l.val).toBasis)
      (cartesianGenerator L (controlScale L) J) := by
  funext J l
  simp only [PulseSystem.generator,matrixTupleEquiv_apply,cartesianGenerator,system]
  rw [orthogonalMatrix_toMatrix,slow_toLinearMap,D_toLinearMap]
  unfold controlScale
  congr 1

lemma generator_trace (L:ℕ) (J:CS) (l:Fin L) : ((system L).generator J l).trace=0 := by
  rw [generator_eq,matrixTupleEquiv_trace]
  have h := traceFree_D_trace l.val J
  have hm := (LinearMap.trace ℝ (H l.val)).map_smul (controlScale L l)
    (traceFreeEnd (D l.val J).toLinearMap)
  simp only [h,smul_zero] at hm
  exact hm

lemma generator_full (L:ℕ) (X:∀l:Fin L,Matrix (Index l.val) (Index l.val) ℝ)
    (hX:∀l,(X l).trace=0) :
    X∈LieSubalgebra.lieSpan ℝ _ (Set.range (system L).generator) := by
  rw [generator_eq]
  exact simultaneous_toMatrix (fun l:Fin L=>(basis l.val).toBasis)
    (cartesianGenerator L (controlScale L))
    (fun X hX=>cartesian_simultaneous L (controlScale L) (controlScale_ne L) hX) X hX

end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_HopfSpectrum
attribute [-instance] _root_.OAI.HarmonicCounterexample.Construction.Stream.instNeZeroNatNCSWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular LinearODE Certificate
open scoped BigOperators InnerProductSpace

lemma d0_bounds (l:ℕ) (i:Index l) : -B l≤d0 l i ∧ d0 l i≤0 := by
  have hlo := D_lower l (Berger.ComplexStructure.block 8) (basis l i)
  have hhi := D_nonpos l (Berger.ComplexStructure.block 8) (basis l i)
  change -(B l*‖basis l i‖^2) ≤ inner ℝ (basis l i) (Dround l (basis l i)) at hlo
  change inner ℝ (basis l i) (Dround l (basis l i))≤0 at hhi
  rw [basis_eigen,inner_smul_right,real_inner_self_eq_norm_sq,(basis l).norm_eq_one] at hlo hhi
  norm_num at hlo hhi
  exact ⟨hlo,hhi⟩

lemma d0_sum (l:ℕ) : (∑i:Index l,d0 l i)=-(B l/15)*(Fintype.card (Index l):ℝ) := by
  have h := D_trace l (Berger.ComplexStructure.block 8)
  rw [LinearMap.trace_eq_matrix_trace ℝ (basis l).toBasis] at h
  change (LinearMap.toMatrix (basis l).toBasis (basis l).toBasis (Dround l).toLinearMap).trace=_ at h
  rw [← orthogonalMatrix_toMatrix,Dround_diagonal,Matrix.trace_diagonal] at h
  simpa only [Fintype.card_fin] using h

def lambda (l:ℕ) (i:Index l) : ℝ :=
  beta*(qstar^(1/15:ℝ)*B l+(qstar^(1/15:ℝ)-qstar^((1/15:ℝ)-1))*d0 l i)
def root (l:ℕ) (i:Index l) : ℝ := -7+Real.sqrt (49+lambda l i)

lemma lambda_exact (l:ℕ) (i:Index l) :
    lambda l i=100000/(101*99853)*(101*B l+d0 l i) := by
  rw [lambda,beta,a_square,Real.rpow_sub_one qstar_pos.ne']
  have hq := (Real.rpow_pos_of_pos qstar_pos (1/15:ℝ)).ne'
  unfold qstar at *
  field_simp
  ring

lemma lambda_pos (l:ℕ) (i:Index l) : 0<lambda l i := by
  rw [lambda_exact]
  have h := (d0_bounds l i).1
  have hb := B_pos l
  apply mul_pos (by norm_num)
  linarith

lemma root_eq (l:ℕ) (i:Index l) : root l i*(root l i+14)=lambda l i := by
  have h := Real.sq_sqrt (show 0≤49+lambda l i by linarith [lambda_pos l i])
  unfold root;nlinarith

lemma mean_root_from_lambda {l:ℕ} (s:Finset (Index l))
    (hs:(∑i∈s,lambda l i)<50000*(50000+14)*(s.card:ℝ)) :
    (∑i∈s,root l i)<50000*(s.card:ℝ) := by
  have h := mean_root_lt s (fun _=>(1:ℝ)) (root l) 14 50000
    (fun _ _=>by norm_num) (by norm_num) (by simpa only [one_mul,root_eq,Finset.sum_const,nsmul_eq_mul,mul_one] using hs)
  simpa only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] using h

lemma full_mean_root {l:ℕ} (hl:l+2≤49963) :
    (∑i:Index l,root l i)<50000*(Fintype.card (Index l):ℝ) := by
  apply mean_root_from_lambda Finset.univ
  simp only [lambda_exact,Finset.card_univ]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,d0_sum]
  simp only [nsmul_eq_mul,Finset.card_univ]
  have hd : 0<(Fintype.card (Index l):ℝ) := by
    exact_mod_cast (show 0<Fintype.card (Index l) by simp only [Fintype.card_fin];have := dim_ge_two l;omega)
  have hb : B l≤(49963:ℝ)*(49963+14) := by
    have hl' : degree l≤49963 := by unfold degree;exact_mod_cast hl
    have h0 := degree_pos l
    unfold B
    nlinarith
  nlinarith

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.RealForm
open ComplexStarModule
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [StarAddMonoid V] [StarModule ℂ V]

lemma eigen_realPart_zero (T : Module.End ℂ V) (hT : ∀ x,T (star x)=star (T x))
    {m : ℝ} (hm : m≠0) {x : V} (hx : T x=(Complex.I*(m:ℂ)) • x)
    (hz : realPart x=0) : x=0 := by
  have h := congrArg realPart hx
  rw [realPart_map T hT,hz,map_zero,realPart_smul] at h
  simp only [Complex.mul_re,Complex.I_re,Complex.ofReal_re,zero_mul,Complex.I_im,
    Complex.ofReal_im,mul_zero,sub_self,zero_smul,Complex.mul_im,one_mul,zero_add,
    zero_sub] at h
  have hi : imaginaryPart x=0 := (smul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left hm
  exact ComplexStarModule.ext (hz.trans (map_zero _).symm) (hi.trans (map_zero _).symm)

lemma eigen_square_realPart (T : Module.End ℂ V) (hT : ∀ x,T (star x)=star (T x))
    {m : ℝ} {x : V} (hx : T x=(Complex.I*(m:ℂ)) • x) :
    restrictReal T (restrictReal T (realPart x))=(-(m^2)) • realPart x := by
  rw [← realPart_map T hT,← realPart_map T hT,hx,map_smul,hx,smul_smul]
  have he : Complex.I*(m:ℂ)*(Complex.I*(m:ℂ))=(-(m^2):ℝ) := by
    calc
      _=Complex.I*Complex.I*(m:ℂ)^2 := by ring
      _=_ := by rw [Complex.I_mul_I]; push_cast <;> ring
  rw [he]
  exact realPart.map_smul _ _
end HarmonicCounterexample.RealForm

end

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial ComplexAngular Berger Berger.ComplexStructure ComplexStarModule

lemma biRealCartesian_injective {p q : ℕ} (hpq : p≠q) :
    Function.Injective (biRealCartesian p q) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro P hP
  have hz : realPart (biHarmonicInclusion p q P)=0 :=
    (realCartesianHarmonic (p+q)).injective (hP.trans ((realCartesianHarmonic (p+q)).map_zero).symm)
  have h := RealForm.eigen_realPart_zero (harmonicField (p+q) (ComplexStructure.block 8))
    (harmonicField_star _ _) (show (p:ℝ)-(q:ℝ)≠0 by exact sub_ne_zero.mpr (by exact_mod_cast hpq))
    (biHarmonic_charge p q P) hz
  exact biHarmonicInclusion_injective p q (h.trans (map_zero _).symm)

lemma biRealCartesian_square (p q : ℕ) (P : biHarmonic (ι:=Fin 8) p q) :
    Angular.rotation ((ComplexStructure.block 8).reindex finSumFinEquiv.symm) (p+q)
      (Angular.rotation ((ComplexStructure.block 8).reindex finSumFinEquiv.symm) (p+q)
        (biRealCartesian p q P))=
      (-((p:ℝ)-(q:ℝ))^2) • biRealCartesian p q P := by
  have h := RealForm.eigen_square_realPart (harmonicField (p+q) (ComplexStructure.block 8))
    (harmonicField_star _ _) (m:=(p:ℝ)-(q:ℝ)) (biHarmonic_charge p q P)
  unfold biRealCartesian
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.coe_restrictScalars]
  rw [← realCartesian_rotation,← realCartesian_rotation,← map_smul]
  apply congrArg (realCartesianHarmonic (p+q))
  exact h
end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular Control ComplexAngular Certificate
open scoped BigOperators

lemma d0_card (l:ℕ) (v:ℝ) :
    ({i:Index l | d0 l i=v}:Finset (Index l)).card=
      Module.finrank ℝ (Module.End.eigenspace (Dround l).toLinearMap v) := by
  classical
  exact (Dround_symmetric l).card_filter_eigenvalues_eq rfl v

lemma bi_eigenspace_dimension (p q:ℕ) (hpq:p≠q) :
    2*hopfMultiplicity p q ≤ Module.finrank ℝ
      (Module.End.eigenspace
        (rotation ((Berger.ComplexStructure.block 8).reindex finSumFinEquiv.symm) (p+q)*
         rotation ((Berger.ComplexStructure.block 8).reindex finSumFinEquiv.symm) (p+q))
        (-((p:ℝ)-(q:ℝ))^2)) := by
  rw [← biharmonic_real_dimension]
  apply eigen_dimension_lower (biRealCartesian p q) (biRealCartesian_injective hpq)
  intro P
  rw [Module.End.mul_apply]
  have square_eq := biRealCartesian_square p q P
  convert square_eq using 1
  all_goals try with_reducible_and_instances rfl

lemma eigen_multiplicity (l p q:ℕ) (hl:p+q=l+2) (hpq:p≠q) :
    2*hopfMultiplicity p q ≤ ({i:Index l | d0 l i= -((p:ℝ)-(q:ℝ))^2}:Finset (Index l)).card := by
  classical
  rw [d0_card]
  have h := bi_eigenspace_dimension p q hpq
  rw [hl] at h
  exact h

end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_SpectralSelection
attribute [-instance] _root_.OAI.HarmonicCounterexample.Construction.Stream.instNeZeroNatNCSWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular LinearODE Certificate
open scoped BigOperators

lemma exists_charge_prefix (l b:ℕ) (hb:2*b<l+2) :
    ∃ s:Finset (Index l),
      (s.card:ℚ)=2*(((l+2:ℕ):ℚ)+7)/7*countPrefix ((l+2:ℕ):ℚ) b ∧
      (∑i∈s,d0 l i)=-(2*(((l+2:ℕ):ℚ)+7)/7*chargePrefix ((l+2:ℕ):ℚ) b:ℚ) := by
  classical
  have hp (p:Fin (b+1)) : p.val≤l+2 := by have := p.isLt;omega
  have hpm (p:Fin (b+1)) : p.val≠l+2-p.val := by have := p.isLt;omega
  have hex (p:Fin (b+1)) : ∃s:Finset (Index l),
      s⊆({i | d0 l i= -((p.val:ℝ)-(l+2-p.val:ℕ))^2}:Finset (Index l)) ∧
      s.card=2*hopfMultiplicity p.val (l+2-p.val) :=
    Finset.exists_subset_card_eq
      (eigen_multiplicity l p.val (l+2-p.val) (by have := hp p;omega) (hpm p))
  choose S hS hcard using hex
  have hd : ((Finset.univ:Finset (Fin (b+1))):Set (Fin (b+1))).PairwiseDisjoint S := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro i hip hiq
    have he : p.val=q.val := charge_distinct (by have := p.isLt;omega)
      (by have := q.isLt;omega)
      ((Finset.mem_filter.mp (hS p hip)).2.symm.trans (Finset.mem_filter.mp (hS q hiq)).2)
    exact hpq (Fin.ext he)
  refine ⟨Finset.univ.biUnion S,?_,?_⟩
  · rw [Finset.card_biUnion hd,Nat.cast_sum]
    simp only [hcard,Nat.cast_mul,Nat.cast_ofNat]
    have he := pairMultiplicity_sum (l+2) b
    rw [← Fin.sum_univ_eq_sum_range] at he
    simp_rw [pairMultiplicity_eq (hp _)] at he
    exact he
  · rw [Finset.sum_biUnion hd]
    have hc : ∀p:Fin (b+1),(∑i∈S p,d0 l i)=
        -(2*(hopfMultiplicity p.val (l+2-p.val):ℝ))*(((l+2:ℕ):ℝ)-2*p.val)^2 := by
      intro p
      rw [Finset.sum_congr rfl (fun i hi=>(Finset.mem_filter.mp (hS p hi)).2),
        Finset.sum_const,hcard,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (hp p)]
      ring
    simp_rw [hc]
    have he := pairMultiplicity_charge_sum (l+2) b
    rw [← Fin.sum_univ_eq_sum_range] at he
    simp_rw [pairMultiplicity_eq (hp _)] at he
    have her : (∑p:Fin (b+1),2*(hopfMultiplicity p.val (l+2-p.val):ℝ)*
        (((l+2:ℕ):ℝ)-2*p.val)^2)=
        ((2*(((l+2:ℕ):ℚ)+7)/7*chargePrefix ((l+2:ℕ):ℚ) b:ℚ):ℝ) := by
      exact_mod_cast he
    rw [← her,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _;ring

lemma exists_selected_group (g:GroupCertificate) :
    ∃s:Finset (Index (g.degree-2)),s.card=g.count ∧
      (∑i∈s,root (g.degree-2) i)<50000*(s.card:ℝ) := by
  have hl : g.degree-2+2=g.degree := by have := g.degree_ge;omega
  obtain ⟨s,hc,hd⟩ := exists_charge_prefix (g.degree-2) g.bound (by rw [hl];exact g.nonmiddle)
  rw [hl,g.count_exact] at hc
  rw [hl,g.charge_exact] at hd
  have hcn : s.card=g.count := by exact_mod_cast hc
  refine ⟨s,hcn,mean_root_from_lambda s ?_⟩
  simp only [lambda_exact]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hd,hcn]
  have hB : B (g.degree-2)=(g.degree:ℝ)*(g.degree+14) := by
    unfold B degree
    have he : ((g.degree-2:ℕ):ℝ)+2=g.degree := by exact_mod_cast hl
    rw [he]
  rw [hB]
  have hm : 100000*(101*(g.degree:ℝ)*(g.degree+14)*g.count-g.charge)<
      101*99853*50000*(50000+14)*g.count := by exact_mod_cast g.strict_margin
  push_cast
  nlinarith

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular LinearODE Certificate
open scoped BigOperators

lemma exists_selection (l:Fin L) : ∃s:Finset (Index l.val),s.card=selectionCount l ∧
    (∑i∈s,root l.val i)<50000*(s.card:ℝ) := by
  classical
  by_cases h:l.val<49962
  · refine ⟨Finset.univ,?_,?_⟩
    · simp only [selectionCount_eq,selectionCountFormula,dite_eq_left h,Finset.card_univ,Fintype.card_fin]
    · simpa only [Finset.card_univ] using full_mean_root (by omega : l.val+2≤49963)
  · let i:Fin 249 := ⟨l.val-49962,by have := l.isLt;unfold L at this;omega⟩
    have hd : (selectedGroup i).degree-2=l.val := by
      rw [selectedGroup_degree];dsimp only [i];omega
    have hs := exists_selected_group (selectedGroup i)
    rw [hd] at hs
    simpa only [selectionCount_eq,selectionCountFormula,dite_eq_right h] using hs

def selected (l:Fin L) : Finset (Index l.val) := Classical.choose (exists_selection l)
lemma selected_card (l:Fin L) : (selected l).card=selectionCount l :=
  (Classical.choose_spec (exists_selection l)).1
lemma selected_mean (l:Fin L) : (∑i∈selected l,root l.val i)<50000*((selected l).card:ℝ) :=
  (Classical.choose_spec (exists_selection l)).2
lemma selected_nonempty (l:Fin L) : (selected l).Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have hm := selected_mean l
  simp only [he,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,mul_zero,lt_self_iff_false] at hm
instance selectionCount_nonzero (l:Fin L) : NeZero (selectionCount l) :=
  ⟨by rw [← selected_card];exact (selected_nonempty l).card_pos.ne'⟩


end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PolarGeometry
attribute [-instance] _root_.OAI.HarmonicCounterexample.Construction.Stream.instNeZeroNatNCSWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule Pulses AngularStream Berger Cartesian
open scoped Topology ContDiff

lemma horizontalSlope_deriv {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hqp : ∀ t,0<q t) (μ t : ℝ) :
    deriv (horizontalSlope μ q) t=deriv (Scale.slope μ) t-deriv (logSlope q) t/15 := by
  exact (((contDiff_const.mul Scale.weight_smooth).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t).hasDerivAt.sub
    (((logSlope_smooth hq hqp).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t).hasDerivAt.div_const 15)).deriv

variable {n : ℕ}
lemma scalar_initial_local (s : ℕ → Fin n → ℝ) (j0 : ℕ) {t : ℝ} (ht : t ≤ time j0) :
    ∀ᶠ u in 𝓝 t,scalar s qstar j0 u=1 := by
  rcases ht.lt_or_eq with ht|ht
  · filter_upwards [eventually_lt_nhds ht] with u hu
    exact scalar_initial s hu.le
  · subst t;exact scalar_start_collar s qstar le_rfl

lemma logSlope_initial_local (s : ℕ → Fin n → ℝ) (j0 : ℕ) {t : ℝ} (ht : t ≤ time j0) :
    logSlope (scalar s qstar j0) t=0 ∧ deriv (logSlope (scalar s qstar j0)) t=0 := by
  have he : scalar s qstar j0 =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := scalar_initial_local s j0 ht
  have hv : logSlope (scalar s qstar j0) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [he.deriv] with u hu
    simp only [deriv_const] at hu
    simp only [logSlope,hu,zero_div]
  exact ⟨hv.eq_of_nhds,by simpa only [deriv_const] using hv.deriv_eq⟩

/-- The early round region is handled by exact radial concavity; the late
 threshold controls all periods, for the same q and c used to tune the equation. -/
theorem scalar_all_curvatures {κ : Type*} (w : LinearODE.PhysicalWord κ)
    {μ : ℝ} (hμ : 0<μ) (hμ1 : μ≤1/4) (ha : Tendsto (Scale.profile μ) atTop (𝓝 a)) :
    ∃ J : ℕ,∀ j0,J≤j0 → ∀ s : ℕ → Fin w.n → ℝ,(∀ j,s j ∈ w.admissible) →
      (∀ t,1/2 ≤ scalar s qstar j0 t ∧ scalar s qstar j0 t ≤ qstar+1/2) ∧
      ∀ t,let q:=scalar s qstar j0
        let u:=horizontalSlope μ q
        let v:=logSlope q
        0 ≤ radialRicciNumerator 16 (u t) (v t) (deriv u t) (deriv v t) ∧
        0 ≤ horizontalRicciNumerator 16 (horizontalScale μ q t) (q t) (u t) (v t) (deriv u t) ∧
        0 ≤ verticalRicciNumerator 16 (horizontalScale μ q t) (q t) (u t) (v t) (deriv u t) (deriv v t) := by
  obtain ⟨J,hJ⟩ := w.curvature_threshold (m:=15) (by norm_num) hμ hμ1 qstar_ge_one ha
    static_horizontal static_vertical
  refine ⟨J,fun j0 hj0 s hs => ?_⟩
  have hb := hJ j0 hj0 s hs
  refine ⟨hb.1,fun t => ?_⟩
  dsimp only
  have hqp (u : ℝ) : 0 < scalar s qstar j0 u := by linarith [(hb.1 u).1]
  rw [horizontalSlope_deriv (scalar_smooth s qstar j0) hqp]
  by_cases ht : t ≤ time j0
  · obtain ⟨hv,hdv⟩ := logSlope_initial_local s j0 ht
    have hq := scalar_initial (qstar:=qstar) s ht
    have hc := Berger.roundRicci_nonnegative (m:=15)
      (by norm_num) (sq_nonneg (Scale.profile μ t))
      (by nlinarith [Scale.profile_pos μ t,Scale.profile_le_one hμ.le t])
      (by linarith [Scale.slope_lower hμ.le hμ1 t]) (Scale.slope_nonpos hμ.le t)
      (Scale.radial_concavity hμ.le hμ1 t)
    simpa only [horizontalScale,horizontalSlope,hv,hdv,hq,Real.one_rpow,mul_one,
      zero_div,sub_zero,show (15:ℝ)+1=16 by norm_num] using hc
  · obtain ⟨j,hj,hlo,hhi⟩ := GlobalGrowth.grid_bracket time_atTop j0 (le_of_not_ge ht)
    have hc := hb.2 j hj t ⟨hlo,hhi⟩
    simpa only [horizontalScale,horizontalSlope,show (15:ℝ)+1=16 by norm_num] using
      And.intro hc.1 (And.intro hc.2.1.le hc.2.2.le)
end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Realization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule AngularStream LinearODE Berger Cartesian Pulses
open FiniteControl.SmoothWord
open scoped Topology ContDiff InnerProductSpace

variable (L:ℕ) [NeZero L]

lemma exists_stream (target:∀l:Fin L,Matrix.SpecialLinearGroup (Index l.val) ℝ) :
    Nonempty (Stream L target) := by
  obtain ⟨w,N,ht⟩ := global_actual_transmission (system L) (geometry L)
    (fun l=>d0 l.val) (fun l=>by convert Dround_diagonal l.val using 1; simp only [system,geometry]) (generator_trace L)
    (generator_full L) target
  let : NeZero w.n := ⟨w.n_ne⟩
  obtain ⟨N',hN'⟩ := scalar_all_curvatures w mu_pos mu_le profile_limit
  let j0 := max N N'
  obtain ⟨s,hs,hzero,hpacket,htrans⟩ := ht j0 (le_max_left _ _)
  obtain ⟨d,hd,hdlocal⟩ := exists_unit_round_gap_selector w.n
  obtain ⟨hqb,hcurv⟩ := hN' j0 (le_max_right _ _) s hs
  refine ⟨⟨w,j0,s,hs,hzero,hpacket,d,(fun t i hi=>(hd t i hi).1),hdlocal,?_,hcurv,?_⟩⟩
  · intro t
    exact ⟨(hqb t).1,(hqb t).2.trans (by norm_num [qstar])⟩
  · intro j hj l
    obtain ⟨D,hD,hDp,z,hz,he⟩ := htrans j hj l
    refine ⟨z,hz,?_⟩
    rw [hD] at he
    exact he

variable {L} {target:∀l:Fin L,Matrix.SpecialLinearGroup (Index l.val) ℝ}
namespace Stream
omit [NeZero L]
variable (F:Stream L target)
lemma q_center (t:ℝ) (ht:t≤0) : F.q t=1 := scalar_initial F.s (ht.trans (time_pos F.j0).le)

def metric : SmoothMetric 16 := bergerMetric F.c F.q F.J F.c_smooth F.q_smooth
  F.c_pos F.q_pos F.J_local F.c_center F.q_center

end Stream
end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Growth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE Cycling Pulses
open scoped Topology BigOperators InnerProductSpace

def selectionEquiv (l:Fin L) : SelectedIndex l ≃ {i//i∈selected l} :=
  (Finset.equivFinOfCardEq (selected_card l)).symm

def selectedIndex (l:Fin L) (i:SelectedIndex l) : Index l.val := (selectionEquiv l i).val

def cyclePermutation (l:Fin L) : Equiv.Perm (Index l.val) := by
  classical
  exact (finRotate (selectionCount l)).extendDomain (selectionEquiv l)

def cycleTarget (l:Fin L) : Matrix.SpecialLinearGroup (Index l.val) ℝ :=
  ⟨signedPermutation (cyclePermutation l) (selectedIndex l 0),signedPermutation_det _ _⟩

def constructedStream : Stream L cycleTarget := Classical.choice (exists_stream L cycleTarget)

def selectedBasis (l:Fin L) (i:SelectedIndex l) : H l.val := basis l.val (selectedIndex l i)

def meanRoot (l:Fin L) : ℝ := (∑i:SelectedIndex l,root l.val (selectedIndex l i))/(selectionCount l:ℝ)

namespace Stream
variable (F:Stream L cycleTarget)

def virtualTransfer (l:Fin L) (j:ℕ) : H l.val→L[ℝ]H l.val :=
  weightedCycle (basis l.val) (cyclePermutation l) (selectedIndex l 0) (F.factor j l) (F.legDiagonal j l)

end Stream
end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE Cycling
open scoped Topology InnerProductSpace
namespace Stream
variable (F:Stream L cycleTarget)

def orbitOperator (l:Fin L) : H l.val→L[ℝ]H l.val :=
  (transferOrbit_linear (F.virtualTransfer l) F.j0).choose

def initialOperator (l:Fin L) : H l.val→L[ℝ]H l.val :=
  Ring.inverse (operatorValue (F.A l) drift (degree l.val) (time F.j0))*F.orbitOperator l

def initialPolynomial (l:Fin L) (i:SelectedIndex l) : H l.val := F.initialOperator l (selectedBasis l i)

def trajectory (l:Fin L) (i:SelectedIndex l) (t:ℝ) : H l.val :=
  operatorValue (F.A l) drift (degree l.val) t (F.initialPolynomial l i)

end Stream
end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Filter Set Schedule LinearODE Cycling Angular Berger Cartesian Matrix Pulses
open scoped Topology ContDiff InnerProductSpace

namespace Stream
variable (F:Stream L cycleTarget)

def harmonic (l:Fin L) (i:SelectedIndex l) : Space 16→ℝ :=
  regularHarmonic (basis l.val).toBasis F.J F.c F.q drift (F.initialPolynomial l i)

end Stream
end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction

lemma selectedFamily_card : euclideanDimension 16 50000 < Fintype.card (Sigma SelectedIndex) := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using selectionCount_surplus

def familyEmbedding : Fin (euclideanDimension 16 50000+1) ↪ Sigma SelectedIndex :=
  Classical.choice (embedding_of_strict_card selectedFamily_card)

end HarmonicCounterexample.Construction

end

end OAI
end


