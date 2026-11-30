-- Prove2me | Definitions.hex_78.hex_ee.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F011
-- name    : BrownianMotion_StochasticIntegral_DoobMeyer_F011
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:09:45.800832+00:00
-- url     : https://prove2.me/theorems/78ee2153-f040-5cae-9ed6-8d5164d0b471
-- title:
--   BrownianMotion definitions: Doob Meyer
-- statement:
--   This module preserves the definitions and supporting declarations in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L975-L1047

import Definitions.hex_ba.hex_00.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F010
import Definitions.hex_2c.hex_29.Def_SourceProof_39180136711e79e32e90ab00
import Definitions.hex_c3.hex_26.Def_SourceProof_3e9edd6466029d4b4a22cbb0
import Definitions.hex_8f.hex_8f.Def_SourceProof_450c844688466746f1f15981
import Definitions.hex_4a.hex_22.Def_SourceProof_6a425905343a05d5d12079b4
import Definitions.hex_7d.hex_d3.Def_SourceProof_83cdda44aae7f0798a4594d6
import Definitions.hex_ba.hex_e5.Def_SourceProof_a96b4a811dd32214c795ee24
import Definitions.hex_78.hex_e3.Def_SourceProof_baf16763936183ab00c2ab4a
import Definitions.hex_ea.hex_41.Def_SourceProof_baff4cd8fff836dc4ac791b3
import Definitions.hex_b6.hex_7e.Def_SourceProof_bfbc38d42c9e3e282f98ea1c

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

/-- For a non-positive constant `a` and a level `b c → ∞`, the supremum over the meshes of the
integral of `a • (stopped value)` over the hitting set `{τₙ(b c) < ⊤}` tends to `0`. The hitting
sets have measure `≤ (-∫ S ⊥) / (b c) → 0` uniformly in the mesh (`measure_tauMesh_lt_top_le`),
and `hd` provides uniform integrability of the stopped values along the lifted stopping times. -/
private lemma tendsto_iSup_setIntegral_tauMesh_zero {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
    [SigmaFiniteFiltration P 𝓕] (hs : Submartingale S 𝓕 P)
    (hd : UniformIntegrable (fun (τ : {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ (∀ ω, T ω ≠ ⊤) ∧
      (Set.range T).Countable}) ↦ stoppedValue S τ.1) 1 P) (hstop : S ⊤ =ᵐ[P] 0)
    (a : ℝ) (ha : a ≤ 0) (b : ℝ≥0 → ℝ) (hb : Tendsto b atTop atTop) :
    Tendsto (fun c : ℝ≥0 ↦ ⨆ k, ENNReal.ofReal
      (∫ ω in {ω | tauMesh S 𝓕 P k (b c) ω < (⊤ : mesh ι k)},
        a * stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P k (b c)) ω ∂P)) atTop (𝓝 0) := by
  have hA_meas (c : ℝ≥0) (k : ℕ) :
      MeasurableSet {ω | tauMesh S 𝓕 P k (b c) ω < (⊤ : mesh ι k)} :=
    (_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P k (b c)).measurableSpace_le _
      ((_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P k (b c)).measurableSet_lt_of_countable' ⊤)
  have hmem (c : ℝ≥0) (k : ℕ) : tauMeshLift S 𝓕 P k (b c) ∈
      {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ (∀ ω, T ω ≠ ⊤) ∧ (Set.range T).Countable} :=
    ⟨_root_.Prove2MeSourceProof.h_baf16763936183ab00c2ab4a S 𝓕 P k (b c), _root_.Prove2MeSourceProof.h_83cdda44aae7f0798a4594d6 S 𝓕 P k (b c),
      _root_.Prove2MeSourceProof.h_450c844688466746f1f15981 S 𝓕 P k (b c)⟩
  -- (1) each set-integral is `|a|` times the `L¹` norm of the stopped value's indicator
  have hbridge (c : ℝ≥0) (k : ℕ) :
      ENNReal.ofReal (∫ ω in {ω | tauMesh S 𝓕 P k (b c) ω < (⊤ : mesh ι k)},
        a * stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P k (b c)) ω ∂P)
      = ENNReal.ofReal |a| * eLpNorm ({ω | tauMesh S 𝓕 P k (b c) ω < (⊤ : mesh ι k)}.indicator
          (stoppedValue S (tauMeshLift S 𝓕 P k (b c)))) 1 P := by
    rw [_root_.Prove2MeSourceProof.h_3e9edd6466029d4b4a22cbb0]
    set g : Ω → ℝ := stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P k (b c))
    have hg_nonpos : g ≤ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.2 fun t : mesh ι k ↦
        (_root_.Prove2MeSourceProof.h_6a425905343a05d5d12079b4 (hs := hs)) hstop t] with ω hω
      simpa only [g, stoppedValue, Function.comp_apply] using
        hω (tauMesh S 𝓕 P k (b c) ω).untopA
    have heLpNorm : eLpNorm ({ω | tauMesh S 𝓕 P k (b c) ω < (⊤ : mesh ι k)}.indicator g) 1 P
        = ENNReal.ofReal (∫ ω in {ω | tauMesh S 𝓕 P k (b c) ω < (⊤ : mesh ι k)}, -g ω ∂P) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (hA_meas c k),
        eLpNorm_one_eq_lintegral_enorm,
        ← ofReal_integral_norm_eq_lintegral_enorm
          ((_root_.Prove2MeSourceProof.h_bfbc38d42c9e3e282f98ea1c (hs := hs)) k (b c)).restrict]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hg_nonpos] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonpos hω]
    rw [heLpNorm, ← ENNReal.ofReal_mul (abs_nonneg a)]
    congr 1
    rw [integral_const_mul, integral_neg, abs_of_nonpos ha]
    ring
  -- (2) the hitting sets shrink in measure, uniformly in the mesh: each is bounded by
  -- `(-∫ S ⊥) / (b c)`, which vanishes as `b c → ∞`
  have hmeas : Tendsto (fun c : ℝ≥0 ↦ ⨆ k, P {ω | tauMesh S 𝓕 P k (b c) ω < (⊤ : mesh ι k)})
      atTop (𝓝 0) := by
    have hrhs : Tendsto (fun c : ℝ≥0 ↦
        ENNReal.ofReal (-∫ ω, S ⊥ ω ∂P) / ENNReal.ofReal (b c)) atTop (𝓝 0) := by
      have htop : Tendsto (fun c : ℝ≥0 ↦ ENNReal.ofReal (b c)) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp hb
      simpa using ENNReal.Tendsto.const_div htop (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hb.eventually_gt_atTop 0] with c hc_pos
    exact iSup_le fun k ↦ _root_.Prove2MeSourceProof.h_baff4cd8fff836dc4ac791b3 hs hstop k hc_pos
  -- (3) it suffices that the `L¹` norms vanish — that is uniform integrability (`hd`) fed the
  -- vanishing measures from (2); the reduction is (1) and pulling out the constant `|a|`
  suffices h : Tendsto (fun c : ℝ≥0 ↦ ⨆ k, eLpNorm
      ({ω | tauMesh S 𝓕 P k (b c) ω < (⊤ : mesh ι k)}.indicator
        (stoppedValue S (tauMeshLift S 𝓕 P k (b c)))) 1 P) atTop (𝓝 0) by
    simp_rw [hbridge, ← ENNReal.mul_iSup]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  exact _root_.Prove2MeSourceProof.h_39180136711e79e32e90ab00 hd
    (A := fun c k ↦ {ω | tauMesh S 𝓕 P k (b c) ω < (⊤ : mesh ι k)})
    (F := fun c k ↦ ⟨tauMeshLift S 𝓕 P k (b c), hmem c k⟩) hA_meas hmeas
end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.
section StepProcesses

end StepProcesses

-- Convergence of convex combinations of the step processes, for generic weights.
section WeightsSumConv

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


