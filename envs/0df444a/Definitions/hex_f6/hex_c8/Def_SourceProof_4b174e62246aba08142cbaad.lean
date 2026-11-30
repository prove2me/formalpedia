-- Prove2me | Definitions.hex_f6.hex_c8.Def_SourceProof_4b174e62246aba08142cbaad
-- name    : SourceProof_4b174e62246aba08142cbaad
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:11:13.802324+00:00
-- url     : https://prove2.me/theorems/f6c8fc35-0f07-5817-a8b8-66051c9fa7ad
-- title:
--   Source proof: exists strict Mono forall ae tendsto of tendsto In Measure
-- statement:
--   This module preserves the source proof of exists strict Mono forall ae tendsto of tendsto In Measure in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1270-L1313

import Definitions.hex_fc.hex_e2.Def_BrownianMotion_StochasticIntegral_ClassD_F000
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Notation
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/

@[expose] public section

open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

section Estimate

section equation5

end equation5

end Estimate

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.
section StepProcesses

end StepProcesses

-- Convergence of convex combinations of the step processes, for generic weights.
section WeightsSumConv


theorem _root_.Prove2MeSourceProof.h_4b174e62246aba08142cbaad {κ Ω E : Type*} [Countable κ]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [PseudoEMetricSpace E]
    {f : κ → ℕ → Ω → E} {g : κ → Ω → E}
    (h : ∀ k, TendstoInMeasure μ (f k) atTop (g k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n ↦ f k (φ n) ω) atTop (𝓝 (g k ω)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨id, strictMono_id, ae_of_all _ fun ω k ↦ isEmptyElim k⟩
  obtain ⟨e, he⟩ := exists_surjective_nat κ
  -- Choose `φ` such that `μ {2⁻ⁿ ≤ edist (f (e k) (φ n)) (g (e k))} ≤ 2⁻ⁿ` for all `k ≤ n`.
  obtain ⟨φ, hφ, hφ_le⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∀ k ∈ Finset.range (n + 1),
      μ {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (f (e k) (φ n) ω) (g (e k) ω)} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    refine extraction_forall_of_eventually (P := fun n m ↦ ∀ k ∈ Finset.range (n + 1),
      μ {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (f (e k) m ω) (g (e k) ω)} ≤ (2 : ℝ≥0∞)⁻¹ ^ n) fun n ↦ ?_
    rw [eventually_all_finset]
    intro k _
    have hk := h (e k) ((2 : ℝ≥0∞)⁻¹ ^ n) (ENNReal.pow_pos (by simp) _)
    exact hk.eventually_le_const (ENNReal.pow_pos (by simp) _)
  refine ⟨φ, hφ, ?_⟩
  rw [ae_all_iff]
  intro k
  obtain ⟨j, rfl⟩ := he k
  -- Borel-Cantelli for the sets shifted by `j`
  let s : ℕ → Set Ω := fun n ↦ {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (f (e j) (φ n) ω) (g (e j) ω)}
  have hs_le n : μ (s (n + j)) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    refine (hφ_le (n + j) j (by simp)).trans ?_
    rw [pow_add]
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (by simp))
  have h_sum : ∑' n, μ (s (n + j)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs_le)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem h_sum] with ω hω
  rw [tendsto_iff_edist_tendsto_0]
  have h_pow : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_pow
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  filter_upwards [eventually_ge_atTop (N + j)] with n hn
  have hn' := hN (n - j) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hn'
  simpa [s] using le_of_not_ge hn'
variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {a : ℕ → StdSimplex ℝ ℕ} {M : Ω → ℝ}

variable [IsFiniteMeasure P]

end WeightsSumConv

-- We define the martingale part in the Doob-Meyer decomposition: the càdlàg modification of the
-- martingale of conditional expectations of the `L¹` limit `martingaleLim`.
section MartingalePartLimDef

section

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}

end

end MartingalePartLimDef

-- We define the predictable part in the Doob-Meyer decomposition: the process minus the càdlàg
-- martingale part.
section PredictablePartLimDef

end PredictablePartLimDef

-- We discretize a stopping time from the right along the meshes.
section MeshCeil

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

end MeshCeil

-- The mesh discretizations make the time index approximable, which gives optional sampling.
section MeshApprox

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

end MeshApprox

-- Convergence of the convex combinations of the predictable parts on the dense set.
section PredictablePartLimConv

end PredictablePartLimConv

-- Helper lemmas about limits of monotone functions.
section MonotoneLim

end MonotoneLim

section PredictablePartLimMono

end PredictablePartLimMono

section PredictableConvexStepPredictable

end PredictableConvexStepPredictable

section PredictablePartIsStronglyPredictable

section StoppedValueIntegrable

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

end StoppedValueIntegrable

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι]
  [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]

end PredictablePartIsStronglyPredictable

section DoobMeyer

end DoobMeyer

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
  [MeasurableSpace ι]

namespace ProbabilityTheory

namespace IsLocalSubmartingale

end IsLocalSubmartingale

end ProbabilityTheory


