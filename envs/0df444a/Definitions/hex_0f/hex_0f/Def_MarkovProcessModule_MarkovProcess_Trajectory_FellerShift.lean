-- Prove2me | Definitions.hex_0f.hex_0f.Def_MarkovProcessModule_MarkovProcess_Trajectory_FellerShift
-- name    : MarkovProcessModule_MarkovProcess_Trajectory_FellerShift
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-27T21:06:54.07922+00:00
-- url     : https://prove2.me/theorems/0f0f162a-2deb-4229-86fc-511f4a2af5f1
-- title:
--   MarkovProcess.Trajectory.FellerShift
-- statement:
--   # Deterministic shifts of Feller trajectory laws
--
--   The canonical continuous trajectory of a conservative Feller kernel semigroup restarts after
--   every deterministic nonnegative time. The proof identifies all finite coordinates of the dense
--   restriction and then uses injectivity of dense restriction on continuous-path kernels.
--
--   This is an unconditional kernel-law identity. The conditional form is in
--   `Trajectory/FellerConditional.lean` and the strong Markov property in
--   `Trajectory/FellerStoppingRestart.lean`; no Hunt-process property is asserted.
--
--   Complete pinned Lean module MarkovProcess.Trajectory.FellerShift by Scott Armstrong (Apache-2.0). Contains the original definitions, instances, theorems and proofs in their original declaration order. Only local MarkovProcess import directives have been rewritten for Prove2Me; source mathematical declarations are unchanged. The bundle must pass Prove2Me's remote compiler before it can be used as a dependency.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/blob/1f8060caa137731fa08029592019eeaf9d997fe5/MarkovProcess/Trajectory/FellerShift.lean

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
import Definitions.hex_01.hex_09.Def_MarkovProcessModule_MarkovProcess_Path_KernelIdentification
import Definitions.hex_13.hex_07.Def_MarkovProcessModule_MarkovProcess_Trajectory_DenseRestrictionMarginals
import Definitions.hex_dc.hex_26.Def_MarkovProcessModule_MarkovProcess_Trajectory_FellerFiniteMarginals
import Definitions.hex_bb.hex_f8.Def_MarkovProcessModule_MarkovProcess_FiniteTime_FiniteSetKernelShift
import Definitions.hex_86.hex_24.Def_MarkovProcessModule_MarkovProcess_Kernel_FiniteRestrictionIdentification

/-!
# Deterministic shifts of Feller trajectory laws

The canonical continuous trajectory of a conservative Feller kernel semigroup restarts after
every deterministic nonnegative time. The proof identifies all finite coordinates of the dense
restriction and then uses injectivity of dense restriction on continuous-path kernels.

This is an unconditional kernel-law identity. The conditional form is in
`Trajectory/FellerConditional.lean` and the strong Markov property in
`Trajectory/FellerStoppingRestart.lean`; no Hunt-process property is asserted.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MarkovProcess
namespace SubMarkovKernelSemigroup

noncomputable section

open IsConservative

variable {alpha : Type*} [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha]
  [LocallyCompactSpace alpha] [StandardBorelSpace alpha] [Nonempty alpha]

/-- Shifting the canonical continuous trajectory by a deterministic nonnegative time gives the
trajectory law mixed against the transition kernel at that time. -/
theorem IsFellerKernelSemigroup.continuousPathTrajectory_map_shift
    (P : SubMarkovKernelSemigroup alpha) (hFeller : P.IsFellerKernelSemigroup)
    (hP : P.IsConservative) (default : ContinuousPath alpha)
    (hK : ∀ x, ∃ p q gamma : ℝ, ∃ M : ℝ≥0,
      IsKolmogorovProcess (fun r omega ↦ omega r)
          (denseTimeTrajectory P hP DenseTime.enumeration
            DenseTime.castOrderEmbedding.toEmbedding x) p q M ∧
        0 < gamma ∧ gamma < (q - 1) / p)
    (s : NNReal) :
    (continuousPathTrajectory P hP default).map (ContinuousPath.shift s) =
      (continuousPathTrajectory P hP default).comp (P s) := by
  let Q := continuousPathTrajectory P hP default
  apply Kernel.map_denseRestriction_injective
  apply Kernel.eq_of_map_finiteRestriction_eq
  intro I
  let S := denseTimePhysicalSet I
  let U := finiteSetTranslate s S
  have hShift := ContinuousPath.measurable_shift_fixed (alpha := alpha) s
  have hDense := ContinuousPath.measurable_denseRestriction (alpha := alpha)
  have hRestrict := Finset.measurable_restrict (X := fun _ ↦ alpha) I
  have hEval : Measurable
      (ContinuousPath.finiteEvaluation (α := alpha) (fun t : U ↦ (t : NNReal))) :=
    (ContinuousPath.continuous_finiteEvaluation
      (α := alpha) (fun t : U ↦ (t : NNReal))).measurable
  have hTranslate := measurable_pullbackFiniteSetTranslate (alpha := alpha) s S
  have hPhysical := DenseTimePath.measurable_pullbackPhysicalSet (alpha := alpha) I
  have hcoordinates :
      I.restrict ∘ (ContinuousPath.denseRestriction (alpha := alpha) ∘
          ContinuousPath.shift (alpha := alpha) s) =
        (DenseTimePath.pullbackPhysicalSet (alpha := alpha) I ∘
          pullbackFiniteSetTranslate (alpha := alpha) s S) ∘
            ContinuousPath.finiteEvaluation (α := alpha)
              (fun t : U ↦ (t : NNReal)) := by
    funext omega t
    change omega (s + DenseTime.castOrderEmbedding t) =
      omega ((finiteSetTranslateEquiv s S
        (DenseTime.physicalSetEquiv I t) : U) : NNReal)
    rw [finiteSetTranslateEquiv_apply]
    rw [DenseTime.physicalSetEquiv_apply]
  calc
    (((Q.map (ContinuousPath.shift s)).map ContinuousPath.denseRestriction).map
          I.restrict) =
        Q.map (I.restrict ∘
          (ContinuousPath.denseRestriction ∘ ContinuousPath.shift s)) := by
      rw [← Kernel.map_comp_right (Q.map (ContinuousPath.shift s)) hDense hRestrict,
        ← Kernel.map_comp_right Q hShift (hRestrict.comp hDense)]
      rw [Function.comp_assoc]
    _ = Q.map ((DenseTimePath.pullbackPhysicalSet I ∘
          pullbackFiniteSetTranslate s S) ∘
            ContinuousPath.finiteEvaluation (fun t : U ↦ (t : NNReal))) := by
      rw [hcoordinates]
    _ = ((Q.map (ContinuousPath.finiteEvaluation
          (fun t : U ↦ (t : NNReal)))).map
            (pullbackFiniteSetTranslate s S)).map
              (DenseTimePath.pullbackPhysicalSet I) := by
      rw [Kernel.map_comp_right Q hEval (hPhysical.comp hTranslate),
        Kernel.map_comp_right (Q.map
          (ContinuousPath.finiteEvaluation (fun t : U ↦ (t : NNReal))))
          hTranslate hPhysical]
    _ = ((finiteSetKernel P U).map (pullbackFiniteSetTranslate s S)).map
          (DenseTimePath.pullbackPhysicalSet I) := by
      rw [hFeller.continuousPathTrajectory_map_finiteTimeSet P hP default hK U]
    _ = ((finiteSetKernel P S).comp (P s)).map
          (DenseTimePath.pullbackPhysicalSet I) := by
      rw [hP.finiteSetKernel_map_pullback_translate P s S]
    _ = ((finiteSetKernel P S).map
          (DenseTimePath.pullbackPhysicalSet I)).comp (P s) := by
      rw [Kernel.map_comp]
    _ = (((Q.map ContinuousPath.denseRestriction).map I.restrict).comp (P s)) := by
      rw [IsConservative.continuousPathTrajectory_map_denseRestriction_map_restrict
        P hP default hK I]
    _ = (((Q.comp (P s)).map ContinuousPath.denseRestriction).map I.restrict) := by
      rw [Kernel.map_comp, Kernel.map_comp]

end
end SubMarkovKernelSemigroup
end MarkovProcess


