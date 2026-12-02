-- Prove2me | solution 1 for DeGiorgi.deGiorgiCutoffTest_memW01p_of_posPart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:32.934997+00:00
-- url     : https://prove2.me/submissions/6075b1ba-7589-42ef-86b2-0c0e8ec9fdcc

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Theorems.hex_6f.hex_33.Thm_DeGiorgi_deGiorgiCutoffTest_memW01p_of_truncWitness

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u η : E → ℝ}
    (hw : MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_comp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω)
    (k : ℝ)
    (hpos :
      ∀ {v : E → ℝ},
        MemW1pWitness 2 v Ω →
          MemW1pWitness 2 (fun x => max (v x) 0) Ω) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  let hwShift : MemW1pWitness 2 (fun x => u x - k) Ω := hw.sub_const hΩ k
  have hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω := by
    exact hpos hwShift
  exact
    deGiorgiCutoffTest_memW01p_of_truncWitness
      hΩ hw_trunc hη hC₀ hC₁ hη_bound hη_grad_bound hη_comp hη_sub
end DeGiorgi
