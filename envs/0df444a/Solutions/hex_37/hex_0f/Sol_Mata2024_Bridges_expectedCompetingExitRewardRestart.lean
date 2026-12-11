-- Prove2me | solution 1 for Mata2024.Bridges.expectedCompetingExitRewardRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:50.350915+00:00
-- url     : https://prove2.me/submissions/d5d9f603-5835-4119-998b-49d01f6897d9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d4.hex_fa.Thm_Noba2021_Bridges_stoppedCompetingExitDiscountFactor
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (U D : Ω→WithTop ℝ≥0) (hU : IsStoppingTime F U) (hD : IsStoppingTime F D)
    (q : ℝ) (hq : 0 < q)
    (G : (ℝ≥0→ℝ)→ℝ) (hG : Measurable G)
    (A B : Ω→ℝ) (hA : Integrable A P) (hB : Integrable B P)
    (hAB : ∀ᵐ ω ∂P,
      let s := (U ω).untopD 0
      B ω = A ω+(if U ω<D ω then Noba2021.disc q (U ω) else 0)*
        G (fun t => M.X (s+t) ω-M.X s ω)) :
    (∫ ω, B ω ∂P) = (∫ ω, A ω ∂P) +
      (∫ ω, if U ω<D ω then Noba2021.disc q (U ω) else 0 ∂P) *
        ∫ ω, G (fun t => M.X t ω) ∂P := by
  let Z (ω : Ω) : ℝ :=
    (if U ω<D ω then Noba2021.disc q (U ω) else 0)*
      G (fun t => M.X ((U ω).untopD 0+t) ω-M.X ((U ω).untopD 0) ω)
  have he : B-A =ᵐ[P] Z := by
    filter_upwards [hAB] with ω ho
    change B ω-A ω=Z ω
    change B ω=A ω+Z ω at ho
    linarith
  have H := Noba2021.Bridges.stoppedCompetingExitDiscountFactor M U D hU hD q hq G hG
  change (∫ ω,Z ω ∂P)=_ at H
  have hh : (∫ ω,Z ω ∂P) = (∫ ω,B ω ∂P)-(∫ ω,A ω ∂P) :=
    (integral_congr_ae he).symm.trans (integral_sub hB hA)
  rw [hh] at H
  linarith
