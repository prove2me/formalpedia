-- Prove2me | solution 1 for Noba2021.Bridges.adaptedRunningSupFromCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:40:24.858491+00:00
-- url     : https://prove2.me/submissions/071d5fb7-89ee-4630-8a09-02ad2eb070d6

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_c0.hex_ba.Thm_Noba2021_Bridges_measurableEverywhereCompactPathSup
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (hXa : Adapted F X)
    (hX : ∀ ω, IsCadlag (fun t => X t ω)) (h0 : ∀ ω, X 0 ω = 0) :
    Adapted F (fun t ω => LevyExtrema.SBA.runSup (fun s => X s ω) t) := by
  intro t
  let V (s : ℝ≥0) (ω : Ω) := max 0 (X (min s t) ω)
  have hVm (s : ℝ≥0) : Measurable[F t] (V s) :=
    measurable_const.max ((hXa _).mono (F.mono (min_le_right s t)) le_rfl)
  have hVc (ω : Ω) (s : ℝ≥0) : ContinuousWithinAt (fun u => V u ω) (Ici s) s := by
    have hh : ContinuousWithinAt (fun u : ℝ≥0 => min u t) (Ici s) s :=
      (continuous_id.min continuous_const).continuousWithinAt
    have hmap : MapsTo (fun u : ℝ≥0 => min u t) (Ici s) (Ici (min s t)) :=
      fun u hu => show min s t ≤ min u t from min_le_min hu le_rfl
    have hY : ContinuousWithinAt (fun u => max 0 (X u ω)) (Ici (min s t)) (min s t) :=
      continuousWithinAt_const.max ((hX ω (min s t)).1)
    exact hY.comp (f := fun u : ℝ≥0 => min u t) hh hmap
  have hb (ω : Ω) : BddAbove ((fun s => |V s ω|) '' Icc 0 t) := by
    obtain ⟨C,hC,h⟩ := Noba2021.Bridges.cadlagCompactBound _ (hX ω) t
    refine ⟨C,?_⟩
    rintro z ⟨s,hs,rfl⟩
    change |max 0 (X (min s t) ω)| ≤ C
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le hC ((le_abs_self _).trans (h _ (min_le_right _ _)))
  have hh := @Noba2021.Bridges.measurableEverywhereCompactPathSup Ω (F t) V t hVm hVc hb
  convert hh using 1
  funext ω
  obtain ⟨C,hC,h⟩ := Noba2021.Bridges.cadlagCompactBound _ (hX ω) t
  have hXb : BddAbove ((fun s => X s ω) '' Icc 0 t) :=
    ⟨C,fun _ ⟨u,hu,he⟩ => he ▸ (le_abs_self _).trans (h u hu.2)⟩
  let Q := LevyExtrema.SBA.runSup (fun s => X s ω) t
  have hQ : 0 ≤ Q := ((Noba2021.Bridges.runningSupForCadlag _ (hX ω) (h0 ω)).2.1 t).2
  change Q = sSup ((fun s => |V s ω|) '' Icc 0 t)
  apply le_antisymm
  · apply csSup_le (show ((fun s => X s ω) '' Icc 0 t).Nonempty from ⟨X 0 ω,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩)
    rintro z ⟨u,hu,rfl⟩
    have H := le_csSup (hb ω) (show |V u ω| ∈ (fun s => |V s ω|) '' Icc 0 t from ⟨u,hu,rfl⟩)
    have hV : V u ω = max 0 (X u ω) := by simp only [V,min_eq_left hu.2]
    rw [hV,abs_of_nonneg (le_max_left _ _)] at H
    exact (le_max_right _ _).trans H
  · apply csSup_le (show ((fun s => |V s ω|) '' Icc 0 t).Nonempty from ⟨|V 0 ω|,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩)
    rintro z ⟨u,hu,rfl⟩
    change |V u ω| ≤ Q
    rw [show V u ω = max 0 (X u ω) by simp only [V,min_eq_left hu.2],
      abs_of_nonneg (le_max_left _ _)]
    exact max_le hQ (le_csSup hXb ⟨u,hu,rfl⟩)
