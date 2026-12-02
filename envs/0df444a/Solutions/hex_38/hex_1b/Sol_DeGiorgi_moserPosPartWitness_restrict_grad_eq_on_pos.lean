-- Prove2me | solution 1 for DeGiorgi.moserPosPartWitness_restrict_grad_eq_on_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:02.349453+00:00
-- url     : https://prove2.me/submissions/12bf355f-9b59-4646-87c7-fa1cdc7a5291

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_6e.hex_f1.Thm_DeGiorgi_moserPosPartWitnessUnitBall_grad_eq_on_pos

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω)
    (hsub : Ω ⊆ Metric.ball (0 : E) 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      0 < u x →
        ((moserPosPartWitnessUnitBall (d := d) (u := u) hu1).restrict hΩ hsub).weakGrad x =
          (hu1.restrict hΩ hsub).weakGrad x := by
  have hbig :
      ∀ᵐ x ∂(volume.restrict Ω),
        0 < u x →
          (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x = hu1.weakGrad x := by
    exact ae_restrict_of_ae_restrict_of_subset hsub <|
      moserPosPartWitnessUnitBall_grad_eq_on_pos (d := d) (u := u) hu1
  filter_upwards [hbig] with x hx hxpos
  exact hx hxpos
end DeGiorgi
