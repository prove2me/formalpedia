-- Prove2me | solution 1 for DeGiorgi.moser_fderiv_norm_zero_outside_tsupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:01.418037+00:00
-- url     : https://prove2.me/submissions/a98c34ac-7867-49e2-9674-ad0f919b666d

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Theorems.hex_25.hex_c3.Thm_DeGiorgi_moserFderivVec_apply
import Theorems.hex_25.hex_6f.Thm_DeGiorgi_moser_norm_fderivVec_eq_norm_fderiv

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x : E} (hx : x ∉ tsupport f) :
    ‖fderiv ℝ f x‖ = 0 := by
  have hvec_zero : moserFderivVec f x = 0 := by
    ext i
    rw [moserFderivVec_apply]
    exact fderiv_apply_zero_outside_of_tsupport_subset
      (Ω := tsupport f) (hf := hf) (hsub := subset_rfl) hx i
  rw [← moser_norm_fderivVec_eq_norm_fderiv (η := f) (x := x), hvec_zero, norm_zero]
end DeGiorgi
