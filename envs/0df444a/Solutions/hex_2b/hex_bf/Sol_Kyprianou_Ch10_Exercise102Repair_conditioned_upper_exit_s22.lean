-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.conditioned_upper_exit_s22
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:49:30.830119+00:00
-- url     : https://prove2.me/submissions/26062c5b-2f6d-4864-bc15-319b39d05428

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_70.hex_82.Thm_Kyprianou_Ch10_Exercise102Repair_actual_conditioned_lower_exit
import Theorems.hex_04.hex_e4.Thm_Kyprianou_Ch10_Exercise102Repair_original_lower_exit_scale_ratio
import Theorems.hex_9d.hex_e0.Thm_Kyprianou_Ch10_Exercise102Repair_finite_strict_exit_times_cannot_tie

open MeasureTheory Set Filter
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow IsLevyConditioning)
open scoped NNReal ENNReal Function Topology
set_option autoImplicit false

open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (x : Time) (hx : 0 < x) (y z : ℝ) (hy0 : 0 ≤ y) (hyx : y < (x : ℝ)) (hxz : (x : ℝ) < z)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C) (hMass : C.tilted univ = 1)
    (hEscape : ∀ᵐ w ∂C.tilted, Tendsto (fun t : Time => X.path t w) atTop atTop)
    (W : Time → ℝ) (hW : IsZeroScaleFunction T W) (hc : Continuous W) :
    C.tilted {w | firstAbove X z w < firstBelow X y w} =
      ENNReal.ofReal (1 - (y/(x : ℝ)) *
        (W (Real.toNNReal (z-(x : ℝ))) / W (Real.toNNReal (z-y)))) := by
  let L := firstBelow X y
  let U := firstAbove X z
  let E := {w | L w < U w}
  let A := {w | U w < L w}
  let Q := C.tilted
  obtain ⟨hE,hLower⟩ := Kyprianou.Ch10.Exercise102Repair.actual_conditioned_lower_exit X hX x y z hy0 hyx C hC
  have hAe : A =ᵐ[Q] Eᶜ := by
    filter_upwards [hEscape] with w hw
    obtain ⟨t,ht⟩ := eventually_atTop.1 (tendsto_atTop.1 hw (z+1))
    let r := max t (1 : Time)
    have hPos : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
    have hZ : z < X.path r w := (lt_add_one _).trans_le (ht r (le_max_left _ _))
    have hU : U w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top
      (sInf_le ⟨ENNReal.coe_ne_top,ENNReal.coe_pos.mpr hPos,by simpa using hZ⟩)
    have hNe : L w ≠ U w :=
      Kyprianou.Ch10.Exercise102Repair.finite_strict_exit_times_cannot_tie (fun t => X.path t w) (hX.1 w) y z (hyx.trans hxz) hU
    apply propext
    change U w < L w ↔ ¬ L w < U w
    exact ⟨not_lt_of_gt,fun h => (le_of_not_gt h).lt_of_ne (Ne.symm hNe)⟩
  have hQ : Q E ≠ ⊤ := ne_top_of_le_ne_top (by rw [hMass]; exact ENNReal.one_ne_top)
    (measure_mono (subset_univ _))
  have hRat := Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio X T hX hL hk hg hs x y z hyx hxz W hW hc hE
  have hWgt : 0 ≤ W (Real.toNNReal (z-(x : ℝ))) / W (Real.toNNReal (z-y)) :=
    div_nonneg (hW.1 _) (hW.1 _)
  have hyx' : 0 ≤ y/(x : ℝ) := div_nonneg hy0 x.coe_nonneg
  calc
    Q A = Q Eᶜ := measure_congr hAe
    _ = 1 - Q E := by rw [measure_compl hE hQ,hMass]
    _ = _ := by
      rw [hLower,hRat,← ENNReal.ofReal_mul hyx',
        ENNReal.ofReal_sub 1 (mul_nonneg hyx' hWgt),ENNReal.ofReal_one]
