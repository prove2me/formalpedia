-- Prove2me | Definitions.hex_3f.hex_38.Def_SourceProof_291ffc8ca7ef0bcf3d562dcf
-- name    : SourceProof_291ffc8ca7ef0bcf3d562dcf
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:06:45.470028+00:00
-- url     : https://prove2.me/theorems/3f3873bb-3550-4479-9ea3-e5df91904179
-- title:
--   Source proof: second estimate
-- statement:
--   This module preserves the source proof of second estimate in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L753-L816

import Definitions.hex_96.hex_47.Def_SourceProof_2d0d11b5f6681670644aa70c
import Definitions.hex_1a.hex_ab.Def_SourceProof_2edd6efb995ae978b42b37f2
import Definitions.hex_fc.hex_c7.Def_SourceProof_715b2000d57ef1fb8bc964f6
import Definitions.hex_3d.hex_fd.Def_SourceProof_873490554cbf425fc0b0c4cb
import Definitions.hex_9b.hex_fa.Def_SourceProof_893f19d4fe718119b87390f0
import Definitions.hex_ba.hex_e5.Def_SourceProof_a96b4a811dd32214c795ee24
import Definitions.hex_a2.hex_58.Def_SourceProof_d6e086fee498289b45791303
import Definitions.hex_a9.hex_dd.Def_SourceProof_da6f5a17c1b646c01b83a446
import Definitions.hex_9b.hex_fd.Def_SourceProof_dab66f02017ba51c0054d3a6
import Definitions.hex_51.hex_c3.Def_SourceProof_dfb42d07b6dd6c4e8d9cabfa
import Definitions.hex_7d.hex_8d.Def_SourceProof_edf8fdf931b2920312dccf52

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


theorem _root_.Prove2MeSourceProof.h_291ffc8ca7ef0bcf3d562dcf {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} (hstop : S ⊤ =ᶠ[ae P] 0)
    (𝓕 : Filtration ι mΩ) (n : ℕ) [SigmaFiniteFiltration P 𝓕] {c : ℝ} (hc : 0 ≤ c)
    (hs : Submartingale S 𝓕 P) :
    c / 2 * P.real {ω | tauMesh S 𝓕 P n c ω < (⊤ : mesh ι n)} ≤
      - ∫ ω in {ω | tauMesh S 𝓕 P n (c / 2) ω < (⊤ : mesh ι n)},
        stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P n (c / 2)) ω ∂P :=
  have hpred_int := _root_.Prove2MeSourceProof.h_dab66f02017ba51c0054d3a6 S 𝓕 P n
  have hstopped_pred_int := _root_.Prove2MeSourceProof.h_da6f5a17c1b646c01b83a446 S 𝓕 P n (c / 2)
  calc
    _ = ∫ ω in {ω | tauMesh S 𝓕 P n c ω < (⊤ : mesh ι n)}, c / 2 ∂P := by simp [mul_comm]
    _ ≤ ∫ ω in {ω | tauMesh S 𝓕 P n c ω < (⊤ : mesh ι n)},
          (predictableSeqTop S 𝓕 P n ω -
            stoppedValue (predictablePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P)
              (tauMesh S 𝓕 P n (c / 2)) ω) ∂P := by
      refine setIntegral_mono_on_ae ?_ ?_ ?_ ?_
      · exact ((_root_.Prove2MeSourceProof.h_2edd6efb995ae978b42b37f2 (hs := hs)) n hc).div_const 2
      · exact (hpred_int.sub hstopped_pred_int).integrableOn
      · refine (iSup_le (meshFiltration 𝓕 n).le) _
          (((_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P n c).measurableSet _).1 ?_).1
        exact (_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P n c).measurableSet_lt_of_countable' ⊤
      · filter_upwards [(_root_.Prove2MeSourceProof.h_893f19d4fe718119b87390f0 (hs := hs)) n hc] with ω hτ hω
        have : c < predictableSeqTop S 𝓕 P n ω := hτ.mp hω
        have := _root_.Prove2MeSourceProof.h_d6e086fee498289b45791303 S 𝓕 P n (by linarith : 0 ≤ c / 2) ω
        linarith
    _ ≤ ∫ ω in {ω | tauMesh S 𝓕 P n (c / 2) ω < (⊤ : mesh ι n)},
          (predictableSeqTop S 𝓕 P n ω -
            stoppedValue (predictablePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P)
              (tauMesh S 𝓕 P n (c / 2)) ω) ∂P := by
      refine setIntegral_mono_set ?_ ?_ ?_
      · exact (hpred_int.sub hstopped_pred_int).integrableOn
      · have hs_mesh : Submartingale (S ∘ Subtype.val) (meshFiltration 𝓕 n) P :=
          (_root_.Prove2MeSourceProof.h_873490554cbf425fc0b0c4cb (hX := hs)) (Subtype.mono_coe (· ∈ (mesh ι n)))
        filter_upwards [ae_restrict_le (_root_.Prove2MeSourceProof.h_2d0d11b5f6681670644aa70c (hs := hs_mesh))] with ω hmono
        simpa [predictableSeqTop, stoppedValue] using hmono le_top
      · exact (_root_.Prove2MeSourceProof.h_edf8fdf931b2920312dccf52 S 𝓕 P n (by linarith)).eventuallyLE
    _ = ∫ ω in {ω | tauMesh S 𝓕 P n (c / 2) ω < (⊤ : mesh ι n)}, predictableSeqTop S 𝓕 P n ω ∂P -
          ∫ ω in {ω | tauMesh S 𝓕 P n (c / 2) ω < (⊤ : mesh ι n)},
            stoppedValue (predictablePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P)
              (tauMesh S 𝓕 P n (c / 2)) ω ∂P := by
      rw [integral_sub]
      · exact hpred_int.integrableOn
      · exact hstopped_pred_int.integrableOn
    _ = ∫ ω in {ω | tauMesh S 𝓕 P n (c / 2) ω < (⊤ : mesh ι n)},
          P[predictableSeqTop S 𝓕 P n |
            (_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P n (c / 2)).measurableSpace] ω ∂P -
              ∫ ω in {ω | tauMesh S 𝓕 P n (c / 2) ω < (⊤ : mesh ι n)},
                stoppedValue (predictablePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P)
                  (tauMesh S 𝓕 P n (c / 2)) ω ∂P := by
      rw [setIntegral_condExp]
      · exact hpred_int
      · exact (_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P n (c / 2)).measurableSet_lt_of_countable' ⊤
    _ = _ := by
      rw [← integral_sub integrable_condExp.restrict hstopped_pred_int.integrableOn, ← integral_neg]
      · refine setIntegral_congr_ae ?_ ?_
        · refine (iSup_le (meshFiltration 𝓕 n).le) _
            (((_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P n (c / 2)).measurableSet _).1 ?_).1
          exact (_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P n (c / 2)).measurableSet_lt_of_countable' ⊤
        · filter_upwards [_root_.Prove2MeSourceProof.h_715b2000d57ef1fb8bc964f6 hs.stronglyAdapted hs.integrable hstop
            (_root_.Prove2MeSourceProof.h_dfb42d07b6dd6c4e8d9cabfa S 𝓕 P n (c / 2)) (_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P n (c / 2))] with ω hω _
          simp at hω
          linarith [hω]
end equation5

end Estimate

section UniformIntegrability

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


