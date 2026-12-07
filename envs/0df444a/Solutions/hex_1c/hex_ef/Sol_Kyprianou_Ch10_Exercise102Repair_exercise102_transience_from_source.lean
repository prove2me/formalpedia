-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.exercise102_transience_from_source
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:24:32.955482+00:00
-- url     : https://prove2.me/submissions/d8429a15-f0d5-4117-90ab-e0110f9410d4

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_87.hex_53.Thm_Kyprianou_Ch10_Exercise102Repair_actual_critical_conditioned_transience
import Theorems.hex_ad.hex_ae.Thm_Kyprianou_Ch10_Exercise102Repair_actual_conditioned_levy_occupation_density

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (hg : Kyprianou.Ch10.StageD.MechanismGrows T)
    (hCritical : CriticalMechanism (Mechanism.psi T)) (x : Time) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C) (W : Time → ℝ)
    (hW : Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W)

    (hc : Continuous W) (hWp : ∀ a : Time, 0 < a → 0 < W a) :
    C.tilted univ = 1 ∧
      (∀ᵐ w ∂C.tilted, Tendsto (fun t : Time => X.path t w) atTop atTop) ∧
      C.tilted {w | Tendsto (fun t : Time => X.path t w) atTop atTop} = 1 := by
  apply Kyprianou.Ch10.Exercise102Repair.actual_critical_conditioned_transience X T hX hL hk hs hCritical x hx C hC W hc hW.1
  intro b hb
  have H := Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density X T hX hL hk hs hg
    x hx C W hC hW hc hWp (Icc (0 : ℝ) b) measurableSet_Icc
  have hSet : Icc (0 : ℝ) b ∩ Ici 0 = Icc 0 b :=
    inter_eq_left.mpr Icc_subset_Ici_self
  rwa [hSet] at H
