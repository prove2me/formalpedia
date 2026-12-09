-- Prove2me | solution 1 for Noba2021.Bridges.barrierInitialCashWhenAlreadyInBand
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:11:16.356737+00:00
-- url     : https://prove2.me/submissions/d927daa8-f380-451a-a1cd-b49ac5af4579

import Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x : ℝ) (ha : Eligible M a) (hx : x∈Icc 0 a) :
    let π := barrier M a x
    ∀ᵐ ω ∂P, π.L 0 ω=0 ∧ π.R 0 ω=0 ∧ reserve M x π 0 ω=x := by
  let π := barrier M a x
  have H := (Noba2021.reflection_exists P F M a x ha).1
  filter_upwards [H.1.2.2,H.2] with ω ho hB
  let l (t : ℝ≥0) := π.L t ω
  let r (t : ℝ≥0) := π.R t ω
  let U (t : ℝ≥0) := reserve M x π t ω
  have hL := ho.2.2.1
  have hR := ho.2.2.2.1
  have hl := Noba2021.Bridges.initialRegulatorAtom l ho.1 hL ho.2.2.2.2.1
  have hr := Noba2021.Bridges.initialRegulatorAtom r ho.2.1 hR ho.2.2.2.2.2
  obtain ⟨S,hS,hLS,hRS⟩ := hB.2.2.2
  have hSep : l 0=0 ∨ r 0=0 := by
    by_cases h : (0:ℝ)∈S
    · left
      have H : pathMeasure l {0}=0 := measure_mono_null (singleton_subset_iff.mpr h) hLS
      rw [hl] at H
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp H) hL
    · right
      have H : pathMeasure r {0}=0 := measure_mono_null (singleton_subset_iff.mpr h) hRS
      rw [hr] at H
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp H) hR
  have hLeft : 0<l 0 → U 0=a := by
    intro hp
    by_contra h
    have H : pathMeasure l {0}=0 := measure_mono_null
      (singleton_subset_iff.mpr (by simpa only [mem_compl_iff,Set.mem_ofPred_eq,le_refl,true_and,Real.toNNReal_zero] using h)) hB.2.1
    rw [hl] at H
    exact hp.not_ge (ENNReal.ofReal_eq_zero.mp H)
  have hRight : 0<r 0 → U 0=0 := by
    intro hp
    by_contra h
    have H : pathMeasure r {0}=0 := measure_mono_null
      (singleton_subset_iff.mpr (by simpa only [mem_compl_iff,Set.mem_ofPred_eq,le_refl,true_and,Real.toNNReal_zero] using h)) hB.2.2.1
    rw [hr] at H
    exact hp.not_ge (ENNReal.ofReal_eq_zero.mp H)
  have hU₀ : U 0=x-l 0+r 0 := by simp [U,reserve, M.levy.start_zero,l,r]
  have hL' : l 0=0 := by
    by_contra h
    have he := hLeft (lt_of_le_of_ne hL (Ne.symm h))
    have hr := hSep.resolve_left h
    rw [hU₀,hr] at he
    linarith [hx.2,lt_of_le_of_ne hL (Ne.symm h)]
  have hR' : r 0=0 := by
    by_contra h
    have he := hRight (lt_of_le_of_ne hR (Ne.symm h))
    rw [hU₀,hL'] at he
    linarith [hx.1,lt_of_le_of_ne hR (Ne.symm h)]
  exact ⟨hL',hR',by simpa only [hL',hR',sub_zero,add_zero] using hU₀⟩
