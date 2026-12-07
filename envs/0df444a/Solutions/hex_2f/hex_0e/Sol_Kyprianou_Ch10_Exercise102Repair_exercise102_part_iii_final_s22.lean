-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.exercise102_part_iii_final_s22
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:48:07.191458+00:00
-- url     : https://prove2.me/submissions/c6dada0a-4900-4be2-baeb-5ecb9498daba

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_2b.hex_bf.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_upper_exit_s22
import Theorems.hex_1c.hex_ef.Thm_Kyprianou_Ch10_Exercise102Repair_exercise102_transience_from_source

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction IsLevyConditioning firstAbove firstBelow)

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (hg : MechanismGrows T) (hCritical : CriticalMechanism (Mechanism.psi T))
    (x : Time) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C) (W : Time → ℝ)
    (hW : IsZeroScaleFunction T W) (hc : Continuous W) (hWp : ∀ a : Time, 0 < a → 0 < W a) :
    (∀ y z : ℝ, 0 ≤ y → y < (x : ℝ) → (x : ℝ) < z →
      C.tilted {w | firstAbove X z w < firstBelow X y w} =
        ENNReal.ofReal (1 - (y/(x : ℝ)) *
          (W (Real.toNNReal (z-(x : ℝ))) / W (Real.toNNReal (z-y))))) ∧
    C.tilted {w | Tendsto (fun t : Time => X.path t w) atTop atTop} = 1 := by
  obtain ⟨hMass,hEscape,hProb⟩ :=
    Kyprianou.Ch10.Exercise102Repair.exercise102_transience_from_source
      X T hX hL hk hs hg hCritical x hx C hC W hW hc hWp
  exact ⟨fun y z hy0 hyx hxz =>
    Kyprianou.Ch10.Exercise102Repair.conditioned_upper_exit_s22
      X T hX hL hk hg hs x hx y z hy0 hyx hxz C hC hMass hEscape W hW hc,hProb⟩
