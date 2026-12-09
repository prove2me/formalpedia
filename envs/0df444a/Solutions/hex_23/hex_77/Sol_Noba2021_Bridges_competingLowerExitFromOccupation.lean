-- Prove2me | solution 1 for Noba2021.Bridges.competingLowerExitFromOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:40:46.738726+00:00
-- url     : https://prove2.me/submissions/87b9d60e-7a3c-4428-80b7-dc371be6931a

import Theorems.hex_bf.hex_e7.Thm_Noba2021_Bridges_exitDiscountFromTimeOccupation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (q : ℝ) (hq : 0<q)
    (U D : Ω → ℝ) (hU : Integrable U P) (hD : Integrable D P)
    (T : Ω → WithTop ℝ≥0)
    (hUD : ∀ᵐ ω ∂P, U ω+D ω=disc q (T ω))
    (O : Ω → ℝ) (hO : Integrable O P)
    (hOcc : ∀ᵐ ω ∂P, O ω=∫ t in {t : ℝ | 0≤t ∧ (Real.toNNReal t:WithTop ℝ≥0)<T ω},
        Real.exp (-q*t) ∂(volume : Measure ℝ)) :
    (∫ ω,D ω ∂P)=1-(∫ ω,U ω ∂P)-q*(∫ ω,O ω ∂P) := by
  have hE : (fun ω => U ω+D ω)=ᵐ[P] (fun ω => 1-q*O ω) := by
    filter_upwards [hUD,hOcc] with ω ho h'
    rw [ho,h',Noba2021.Bridges.exitDiscountFromTimeOccupation q hq (T ω)]
  have H := integral_congr_ae hE
  rw [integral_add hU hD,integral_sub (integrable_const 1) (hO.const_mul q),
    integral_const,probReal_univ,one_smul,integral_const_mul] at H
  linarith
