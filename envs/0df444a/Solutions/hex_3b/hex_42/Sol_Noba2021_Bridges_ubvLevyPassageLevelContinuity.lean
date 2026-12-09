-- Prove2me | solution 1 for Noba2021.Bridges.ubvLevyPassageLevelContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:34:31.482581+00:00
-- url     : https://prove2.me/submissions/6f4ceafd-dd76-4d20-af75-b0d2bfd7d53d

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_4c.hex_80.Thm_Noba2021_Bridges_ubvRestartImmediate
import Theorems.hex_86.hex_3e.Thm_Noba2021_Bridges_passageContinuityFromQLC
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ¬ BV M) (a : ℝ) :
    ∀ᵐ ω ∂P,
      (@ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => firstAbove M.X b ω) a) ∧
      (@ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => firstAbove (fun t w => -M.X t w) b ω) a) := by
  have witness (u : WithTop ℝ≥0) (hu : u ≠ ⊤) :
      u = ((u.untopD (0:ℝ≥0):ℝ≥0):WithTop ℝ≥0) := by
    cases u with
    | top => exact (hu rfl).elim
    | coe r => simp only [WithTop.untopD_coe]
  have hQL (T : Ω → WithTop ℝ≥0) (Tn : ℕ → Ω → WithTop ℝ≥0)
      (hT : IsStoppingTime F T) (hTn : ∀ n, IsStoppingTime F (Tn n))
      (hmo : ∀ ω, Monotone (fun n => Tn n ω))
      (hlim : ∀ ω, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω))) :=
    (Kyprianou.Ch03.quasiLeftContinuousAlongStoppingTimes P F M.X M.levy M.natural T Tn
      (fun ω => (T ω).untopD 0) (fun n ω => (Tn n ω).untopD 0)
      (fun ω hw => witness _ (bne_iff_ne.mp hw)) (fun n ω hw => witness _ (bne_iff_ne.mp hw))
      hT hTn (Eventually.of_forall hmo) (Eventually.of_forall hlim)).1
  have hR (T : Ω → WithTop ℝ≥0) (hT : IsStoppingTime F T) :=
    Noba2021.Bridges.ubvRestartImmediate M hB T hT (fun ω => (T ω).untopD 0)
      (fun ω hw => witness _ hw)
  have ho := Noba2021.Bridges.passageContinuityFromQLC M M.X M.adapted
    (M.levy.cadlag_ae.mono fun _ ho => fun t => (ho t).1)
    (fun T Tn hT hTn hmo hlim => (hQL T Tn hT hTn hmo hlim).mono
      (fun ω hw hf => hw (bne_iff_ne.mpr hf)))
    (fun T hT => (hR T hT).mono fun _ hw hf => (hw hf).1) a
  have ho' := Noba2021.Bridges.passageContinuityFromQLC M (fun t ω => -M.X t ω)
    (fun t => (M.adapted t).neg)
    (M.levy.cadlag_ae.mono fun _ ho => fun t => (ho t).1.neg)
    (fun T Tn hT hTn hmo hlim => (hQL T Tn hT hTn hmo hlim).mono
      (fun ω hw hf => (hw (bne_iff_ne.mpr hf)).neg))
    (fun T hT => (hR T hT).mono fun ω hw hf => by
      have hh := (hw hf).2
      let s := (T ω).untopD 0
      have he : firstAbove (fun t (_ : Unit) => -M.X (s+t) ω - -M.X s ω) 0 () =
          firstBelow (fun t (_ : Unit) => M.X (s+t) ω-M.X s ω) 0 () := by
        unfold firstAbove firstBelow
        congr 1
        ext t
        have h (u : ℝ≥0) : -M.X (s+u) ω - -M.X s ω = -(M.X (s+u) ω-M.X s ω) := by ring
        simp only [mem_setOf_eq,h,neg_pos]
      rw [he]
      exact hh) a
  exact ho.and ho'
