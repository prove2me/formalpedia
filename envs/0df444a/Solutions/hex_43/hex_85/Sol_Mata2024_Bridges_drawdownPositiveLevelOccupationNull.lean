-- Prove2me | solution 1 for Mata2024.Bridges.drawdownPositiveLevelOccupationNull
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:11:14.536836+00:00
-- url     : https://prove2.me/submissions/303f4c2f-e6df-4261-b3b3-2bf68d746cd6

import Theorems.hex_0e.hex_61.Thm_Mata2024_Bridges_levyShiftedPastLevelOccupation
import Theorems.hex_93.hex_bf.Thm_Mata2024_Bridges_flatPastForPositiveDrawdownAE
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hLevel : ∀ a : ℝ, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), P {ω | M.X t.toNNReal ω = a} = 0)
    (D : ℝ≥0→Ω→ℝ) (hD : Adapted F D)
    (hEq : ∀ᵐ ω ∂P, ∀ t,
      D t ω = LevyExtrema.SBA.runSup (fun u => M.X u ω) t-M.X t ω)
    (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), D t.toNNReal ω ≠ a := by
  let μ := volume.restrict (Ici (0:ℝ))
  let s (q : ℚ) : ℝ≥0 := (q:ℝ).toNNReal
  have hs (q : ℚ) : (s q : ℝ) = max (q:ℝ) 0 := rfl
  have hQ (q : ℚ) : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, (s q:ℝ)<t →
      D (s q) ω-(M.X t.toNNReal ω-M.X (s q) ω) ≠ a := by
    have H := Mata2024.Bridges.levyShiftedPastLevelOccupation M hLevel (s q) (D (s q)) (hD (s q)) a
    exact H.mono (fun ω ho => ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp ho))
  have hAll := ae_all_iff.mpr hQ
  filter_upwards [hAll,hEq,M.levy.cadlag_ae] with ω ho hEq hc
  have hFlat := Mata2024.Bridges.flatPastForPositiveDrawdownAE (fun t => M.X t ω) hc
    (congrFun M.levy.start_zero ω)
  have ht0 : ∀ᵐ t : ℝ ∂μ, 0 < t := by
    have hne : ∀ᵐ t : ℝ ∂μ, t ≠ 0 :=
      ae_restrict_of_ae ((Set.countable_singleton (0:ℝ)).ae_notMem volume)
    filter_upwards [hne,ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with t hne ht
    exact lt_of_le_of_ne ht hne.symm
  filter_upwards [ae_all_iff.mpr ho,hFlat,ht0] with t hp hF ht hbad
  have hd : M.X t.toNNReal ω < LevyExtrema.SBA.runSup (fun u => M.X u ω) t.toNNReal := by
    rw [hEq] at hbad
    linarith
  obtain ⟨q,hqt,hS⟩ := hF hd ht
  have H := hp q ((hs q).trans_lt hqt)
  apply H
  rw [hEq,(show LevyExtrema.SBA.runSup (fun u => M.X u ω) (s q) =
      LevyExtrema.SBA.runSup (fun u => M.X u ω) t.toNNReal from by
    rw [← (Real.toNNReal_coe (r:=s q)),hs]; exact hS)]
  rw [hEq] at hbad
  linarith
