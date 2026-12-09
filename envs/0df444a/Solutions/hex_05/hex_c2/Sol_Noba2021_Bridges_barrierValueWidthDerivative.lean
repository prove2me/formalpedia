-- Prove2me | solution 1 for Noba2021.Bridges.barrierValueWidthDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:24:24.703115+00:00
-- url     : https://prove2.me/submissions/38d9b9ba-0ebf-4eee-bb4b-c99ddb16f6ea

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f6.hex_4e.Thm_Noba2021_lemma4_2
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M)
    (q : ℝ) (hq : 0 < q) (β x a : ℝ) (ha : 0 < a) :
    let den := 1 - nu M q a * nuX M q 0 a
    0 < den ∧ Tendsto (fun ε : ℝ => (v M q β (a+ε) x-v M q β a x)/ε)
      (𝓝[>] 0) (𝓝 (nuX M q x a * (β * nu M q a-1)/den)) := by
  dsimp only
  obtain ⟨hd,hL,hR⟩ := Noba2021.lemma4_2 P F M hM q hq x a ha
  refine ⟨hd,?_⟩
  have H := hL.sub (tendsto_const_nhds.mul hR (a := β))
  convert H using 1
  · funext ε
    unfold v
    rw [← mul_div_assoc,← sub_div]
    ring
  · congr 1
    rw [← mul_div_assoc,← sub_div]
    ring
