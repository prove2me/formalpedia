-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_csbp_has_no_negative_physical_jumps
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:58:19.297852+00:00
-- url     : https://prove2.me/submissions/c8367982-e894-4488-b256-aa6e9c87ca49

import Theorems.hex_0b.hex_b4.Thm_Kyprianou_Ch10_LampertiRepair_branching_mechanism_quadratic_upper
import Theorems.hex_c9.hex_b6.Thm_Kyprianou_Ch10_LampertiRepair_downward_bands_detect_any_jump
import Theorems.hex_e0.hex_2f.Thm_Kyprianou_Ch10_LampertiRepair_downward_square_grid_exp_rate
import Theorems.hex_a4.hex_b2.Thm_Kyprianou_Ch10_LampertiRepair_downward_bands_grid_null
import Theorems.hex_f4.hex_59.Thm_Kyprianou_Ch10_LampertiRepair_cumulant_quadratic_step_bound
import Theorems.hex_71.hex_40.Thm_Kyprianou_Ch10_LampertiRepair_original_population_downward_chernoff
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T) (x : Time) :
    ∀ᵐ w ∂Y.law x, ∀ t : Time, 0 < t → ∀ ℓ : Mass,
      Tendsto (fun s : Time => Y.process s w) (𝓝[<] t) (𝓝 ℓ) →
      ℓ ≤ Y.process t w := by
  obtain ⟨u,hu,hLap⟩ := hID
  obtain ⟨C,hC,hQuadratic⟩ := Kyprianou.Ch10.LampertiRepair.branching_mechanism_quadratic_upper T
  apply Kyprianou.Ch10.LampertiRepair.downward_bands_detect_any_jump Y hY x
  intro a b hab
  let d : ℝ := (a : ℝ) - (b : ℝ)
  let K : ℝ := C * a
  let g (n : ℕ) : ℕ := (n+1)^2
  let p (n : ℕ) : Mass := ENNReal.ofReal (Real.exp (K-d*((n : ℝ)+1)))
  have hd : 0 < d := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  have hg : Tendsto g atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
      tendsto_id
  have hp : Tendsto (fun n => ((g n + 1 : ℕ) : Mass) * p n) atTop (𝓝 0) :=
    Kyprianou.Ch10.LampertiRepair.downward_square_grid_exp_rate d K hd
  refine Kyprianou.Ch10.LampertiRepair.downward_bands_grid_null (Y.law x) Y.process a b g hg p hp ?_
  intro s n
  let q : Time := (n+1 : ℕ)
  let h : Time := 1/(g n + 1 : Time)
  have hCastQ : (q : ℝ) = (n : ℝ)+1 := by simp [q]
  have hCastH : (h : ℝ) = 1/((q : ℝ)^2+1) := by
    simp [q,g,h]
  have hError : C*(1+(q : ℝ)^2)*(h : ℝ) = C := by
    rw [hCastH]
    field_simp [show ((q : ℝ)^2+1) ≠ 0 by positivity]
    <;> ring
  have hLower := Kyprianou.Ch10.LampertiRepair.cumulant_quadratic_step_bound T u hu C hC hQuadratic q (h : ℝ) NNReal.zero_le_coe
  rw [hError] at hLower
  have hu0 := (hu.2 (h : ℝ) NNReal.zero_le_coe q).1
  refine (Kyprianou.Ch10.LampertiRepair.original_population_downward_chernoff Y hM u hLap x s h q a b).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [Real.coe_toNNReal _ hu0,← hCastQ]
  dsimp only [K,d]
  nlinarith only [mul_le_mul_of_nonneg_right hLower (NNReal.coe_nonneg a)]
