-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Modulus.isCompact_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:16:01.879195+00:00
-- url     : https://prove2.me/submissions/3b49794a-bb69-49c8-babf-96194f642819

import Mathlib
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Theorems.hex_20.hex_53.Thm_GroundTheory_Automorphic_GJGlobal_Modulus_unitBall_eq
import Theorems.hex_ae.hex_a8.Thm_GroundTheory_Automorphic_GJGlobal_Modulus_isClosed_unitBall
import Theorems.hex_e4.hex_a6.Thm_GroundTheory_Automorphic_Reduction_norm_le_euclidNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal GroundTheory.Automorphic.GJGlobal.Modulus
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal.Modulus
theorem _root_.solution : IsCompact (unitBall : Set (Fin n → 𝔸[K])) := by
  set C : Set 𝔸[K] := {a | (∀ w, ‖a.1 w‖ ≤ 1) ∧ a.2 ∈ integralFiniteAdeles (𝓞 K) K}
  have hC : IsCompact C := by
    have hB : IsCompact (Set.univ.pi fun w : InfinitePlace K =>
        Metric.closedBall (0 : w.Completion) 1) :=
      isCompact_univ_pi fun w => isCompact_closedBall 0 1
    have h := hB.prod (isCompact_integralFiniteAdeles K)
    have hCeq : C = (Set.univ.pi fun w : InfinitePlace K =>
        Metric.closedBall (0 : w.Completion) 1) ×ˢ
          (integralFiniteAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) := by
      ext a
      change _ ↔ (a.1 ∈ Set.univ.pi (fun w : InfinitePlace K =>
        Metric.closedBall (0 : w.Completion) 1) ∧ a.2 ∈ (integralFiniteAdeles (𝓞 K) K : Set _))
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun w _ => mem_closedBall_zero_iff.mpr (h1 w), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun w => mem_closedBall_zero_iff.mp (h1 w (Set.mem_univ w)), h2⟩
    rw [hCeq]
    exact h
  refine (isCompact_univ_pi fun _ : Fin n => hC).of_isClosed_subset isClosed_unitBall ?_
  intro x hx i _
  rw [unitBall_eq] at hx
  refine ⟨fun w => ?_, hx.2 i⟩
  exact (norm_le_euclidNorm (infComp w x) i).trans (hx.1 w)
end GroundTheory.Automorphic.GJGlobal.Modulus
