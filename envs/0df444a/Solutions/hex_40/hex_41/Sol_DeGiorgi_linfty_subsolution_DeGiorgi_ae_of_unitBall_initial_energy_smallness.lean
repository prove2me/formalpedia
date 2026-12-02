-- Prove2me | solution 1 for DeGiorgi.linfty_subsolution_DeGiorgi_ae_of_unitBall_initial_energy_smallness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:39:24.743139+00:00
-- url     : https://prove2.me/submissions/5aa4c2b6-d1d3-4deb-b0ac-2b8a37019a79

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_6b.hex_7b.Thm_DeGiorgi_deGiorgiEnergySeq_zero_le_integral_sq_posPartZero_on_unitBall
import Theorems.hex_96.hex_b3.Thm_DeGiorgi_linfty_subsolution_DeGiorgi_ae_of_smallness

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ 1) volume)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hsmall0 :
      ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      max (u x) 0 ≤ lamStar := by
  have hsmall :
      deGiorgiEnergySeq u x₀ lamStar 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) := by
    exact
      (deGiorgiEnergySeq_zero_le_integral_sq_posPartZero_on_unitBall hLamStar (hAint 0) hposInt).trans
        hsmall0
  exact linfty_subsolution_DeGiorgi_ae_of_smallness
    hd hK hLamStar hStarInt hAint hpre hsmall
end DeGiorgi
