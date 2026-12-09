-- Prove2me | solution 1 for Noba2021.Bridges.adaptedPostStopDriver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:17:55.044518+00:00
-- url     : https://prove2.me/submissions/2af92c2f-b11c-4922-ad8f-de0e0926b4a3

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_82.hex_a7.Thm_Noba2021_Bridges_boundedRightContinuousJointMeasurable
import Theorems.hex_1d.hex_9d.Thm_Noba2021_Bridges_cadlagPathMinusStopped
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (hA : Adapted F X) (hC : ∀ ω, IsCadlag (fun t => X t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    let Z (t : ℝ≥0) (ω : Ω) := X t ω-X ((min (t:WithTop ℝ≥0) (τ ω)).untopD 0) ω
    Adapted F Z ∧ (∀ ω, Z 0 ω = 0 ∧ IsCadlag (fun t => Z t ω)) ∧
      (∀ ω (t : ℝ≥0), (t:WithTop ℝ≥0) ≤ τ ω → Z t ω = 0) ∧
      (∀ ω (s : ℝ≥0), τ ω = (s:WithTop ℝ≥0) → ∀ u : ℝ≥0, Z (s+u) ω = X (s+u) ω-X s ω) := by
  dsimp only
  let ρ (t : ℝ≥0) (ω : Ω) := (min (t:WithTop ℝ≥0) (τ ω)).untopD 0
  let Z (t : ℝ≥0) (ω : Ω) := X t ω-X (ρ t ω) ω
  have H (t : ℝ≥0) (ω : Ω) : ρ t ω ≤ t := by
    cases h : τ ω with
    | top => simp only [ρ,h,min_eq_left le_top,WithTop.untopD_coe,le_rfl]
    | coe s =>
      simp only [ρ,h,← WithTop.coe_min,WithTop.untopD_coe]
      exact min_le_left _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    have h₀ : Measurable[F t] (fun ω => min (τ ω) (t:WithTop ℝ≥0)) :=
      (hτ.min_const t).measurable_of_le (fun _ => min_le_right _ _)
    have hρ : Measurable[F t] (ρ t) := by
      simpa only [ρ,Function.comp_def,min_comm] using (WithTop.measurable_untopD (0:ℝ≥0)).comp h₀
    let ψ (ω : Ω) : Iic t := ⟨ρ t ω,H t ω⟩
    have hψ : Measurable[F t] ψ := hρ.subtype_mk
    have hJ := @Noba2021.Bridges.boundedRightContinuousJointMeasurable Ω (F t) X t
      (fun s hs => (hA s).mono (F.mono hs) le_rfl) (fun ω s => (hC ω s).1)
    have hY := hJ.comp (hψ.prodMk measurable_id)
    exact (hA t).sub hY
  · intro ω
    change Z 0 ω = 0 ∧ IsCadlag (fun t => Z t ω)
    cases h : τ ω with
    | top =>
      have he : (fun t => Z t ω) = fun _ : ℝ≥0 => (0:ℝ) := by funext t; simp only [Z,ρ,h,min_eq_left le_top,WithTop.untopD_coe,sub_self]
      have hzero : IsCadlag (fun _ : ℝ≥0 => (0:ℝ)) :=
        fun _ => ⟨continuousWithinAt_const,⟨0,tendsto_const_nhds⟩⟩
      exact ⟨congrFun he 0,he.symm ▸ hzero⟩
    | coe s =>
      have he : (fun t => Z t ω) = fun t => X t ω-X (min t s) ω := by
        funext t
        simp only [Z,ρ,h,← WithTop.coe_min,WithTop.untopD_coe]
      have hh := Noba2021.Bridges.cadlagPathMinusStopped (fun t => X t ω) (hC ω) s
      dsimp only at hh
      rw [show Z 0 ω = (fun t => Z t ω) 0 from rfl,he]
      exact ⟨hh.2.1,hh.1⟩
  · intro ω t ht
    simp only [min_eq_left ht,WithTop.untopD_coe,sub_self]
  · intro ω s hs u
    simp only [hs,← WithTop.coe_min,WithTop.untopD_coe,min_eq_right (le_self_add : s ≤ s+u)]
