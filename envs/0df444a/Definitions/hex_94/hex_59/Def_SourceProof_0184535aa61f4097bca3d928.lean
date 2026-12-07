-- Prove2me | Definitions.hex_94.hex_59.Def_SourceProof_0184535aa61f4097bca3d928
-- name    : SourceProof_0184535aa61f4097bca3d928
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:22:24.537463+00:00
-- url     : https://prove2.me/theorems/9459e197-ad53-400a-a617-dadd072a3748
-- title:
--   Source proof: uniform Integrable predictable Seq Top
-- statement:
--   This module preserves the source proof of uniform Integrable predictable Seq Top in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1049-L1103

import Definitions.hex_78.hex_ee.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F011
import Definitions.hex_ad.hex_4d.Def_SourceProof_2fde1ec29b675e2a9b9846b7
import Definitions.hex_6d.hex_88.Def_SourceProof_586beb72492e4e97b3a703f2
import Definitions.hex_4a.hex_22.Def_SourceProof_6a425905343a05d5d12079b4
import Definitions.hex_86.hex_68.Def_SourceProof_739bb07317d4d6ea42efbc63
import Definitions.hex_3d.hex_fd.Def_SourceProof_873490554cbf425fc0b0c4cb
import Definitions.hex_9b.hex_fd.Def_SourceProof_dab66f02017ba51c0054d3a6
import Definitions.hex_70.hex_b4.Def_SourceProof_e3c22024db1e591c39b9a080

open private tendsto_iSup_setIntegral_tauMesh_zero from Definitions.hex_78.hex_ee.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F011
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


theorem _root_.Prove2MeSourceProof.h_0184535aa61f4097bca3d928 {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ}
    {𝓕 : Filtration ι mΩ} (hs : Submartingale S 𝓕 P)
    (hd : UniformIntegrable (fun (τ : {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ (∀ ω, T ω ≠ ⊤) ∧
      (Set.range T).Countable}) ↦ stoppedValue S τ.1) 1 P) (hstop : S ⊤ =ᵐ[P] 0) :
    UniformIntegrable (predictableSeqTop S 𝓕 P) 1 P := by
  refine (_root_.Prove2MeSourceProof.h_e3c22024db1e591c39b9a080 (fun n => ?_)
    (fun n => ?_) (fun n => ?_)).2 ?_
  · exact (_root_.Prove2MeSourceProof.h_739bb07317d4d6ea42efbc63
      (S ∘ Subtype.val) (meshFiltration 𝓕 n) P).stronglyMeasurable.aestronglyMeasurable
  · have hs_mesh : Submartingale (S ∘ Subtype.val) (meshFiltration 𝓕 n) P :=
      (_root_.Prove2MeSourceProof.h_873490554cbf425fc0b0c4cb (hX := hs)) (Subtype.mono_coe (· ∈ (mesh ι n)))
    filter_upwards [(_root_.Prove2MeSourceProof.h_2fde1ec29b675e2a9b9846b7 (hs := hs_mesh))] with ω hω using hω ⊤
  · exact _root_.Prove2MeSourceProof.h_dab66f02017ba51c0054d3a6 S 𝓕 P n
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (a := 0) (h := fun c : ℝ≥0 ↦
      (⨆ k, ENNReal.ofReal (∫ ω in {ω | tauMesh S 𝓕 P k (c / 2) ω < (⊤ : mesh ι k)}, (-2) *
        stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P k (c / 2)) ω ∂P)) +
          ⨆ k, ENNReal.ofReal (∫ ω in {ω | tauMesh S 𝓕 P k c ω < (⊤ : mesh ι k)},
            -stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P k c) ω ∂P)) tendsto_const_nhds ?_ ?_ ?_
    · rw [← zero_add (0 : ℝ≥0∞)]
      apply Tendsto.add
      · exact tendsto_iSup_setIntegral_tauMesh_zero hs hd hstop (-2) (by norm_num)
          (fun c => c / 2) ((NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_div_const (by norm_num))
      · simpa using tendsto_iSup_setIntegral_tauMesh_zero hs hd hstop (-1) (by norm_num)
          (fun c => c) (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    · filter_upwards with c using by positivity
    · filter_upwards with c
      calc
        ⨆ k, ENNReal.ofReal (∫ ω in {ω | c < predictableSeqTop S 𝓕 P k ω},
          predictableSeqTop S 𝓕 P k ω ∂P) ≤ ⨆ k, ENNReal.ofReal
            (∫ ω in {ω | tauMesh S 𝓕 P k (c / 2) ω < (⊤ : mesh ι k)}, (-2) *
              stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P k (c / 2)) ω ∂P +
                ∫ ω in {ω | tauMesh S 𝓕 P k c ω < (⊤ : mesh ι k)},
                  -stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P k c) ω ∂P) := by
          gcongr with k
          exact _root_.Prove2MeSourceProof.h_586beb72492e4e97b3a703f2 hstop 𝓕 k c.2 hs
        _ = ⨆ k, ENNReal.ofReal
            (∫ ω in {ω | tauMesh S 𝓕 P k (c / 2) ω < (⊤ : mesh ι k)}, (-2) *
              stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P k (c / 2)) ω ∂P) +
                ENNReal.ofReal (∫ ω in {ω | tauMesh S 𝓕 P k c ω < (⊤ : mesh ι k)},
                  -stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P k c) ω ∂P) := by
          congr with k
          have hmesh : ∀ᵐ ω ∂P, ∀ t : mesh ι k, S t ω ≤ 0 :=
            ae_all_iff.2 fun t => (_root_.Prove2MeSourceProof.h_6a425905343a05d5d12079b4 (hs := hs)) hstop t
          apply ENNReal.ofReal_add
          all_goals
            apply integral_nonneg_of_ae
            simp only [stoppedValue, Function.comp_apply]
          · filter_upwards [ae_restrict_of_ae hmesh] with ω hω
            exact mul_nonneg_of_nonpos_of_nonpos (by simp) (hω ((tauMesh S 𝓕 P k (c / 2) ω).untopA))
          · filter_upwards [ae_restrict_of_ae hmesh] with ω hω
            exact neg_nonneg.2 (hω ((tauMesh S 𝓕 P k c ω).untopA))
        _ ≤ _ := iSup_add_le _ _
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


