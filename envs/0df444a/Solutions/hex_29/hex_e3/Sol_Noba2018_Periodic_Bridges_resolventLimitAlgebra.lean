-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.resolventLimitAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:10:57.336098+00:00
-- url     : https://prove2.me/submissions/57a4f5e9-c5db-41aa-88f2-e9d4f97d2eb9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
open Noba2018.Periodic AvramDividend.Classical MeasureTheory
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W V : ℝ → ℝ) (b x : ℝ) (hθ : phi L (q+r) ≠ 0)
    (hg : g L q r W b ≠ 0) :
    let θ := phi L (q+r)
    let A := W x+r*convolution W V b x-r*W b*Wbar V (x-b)-V (x-b)*g L q r W b/θ
    let B := r*(V (x-b)/θ^2-Wdouble V (x-b))
    let C := r*(V (x-b)/θ-Wbar V (x-b))
    let H := V (x-b)*Ztilt L q r W b-r*convolution W V b x
    profile L q r W V b x = r*A/(θ*g L q r W b)+B ∧
       A = W x-H+W b*C := by
  dsimp only
  constructor
  · unfold profile
    field_simp [hθ,hg]
    ring
  · unfold g
    field_simp [hθ]
    ring
