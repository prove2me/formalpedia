-- Prove2me | solution 1 for DeGiorgi.positivePartSub_grad_zero_on_sublevel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:34:51.134908+00:00
-- url     : https://prove2.me/submissions/b9ab3c07-628f-4409-acd5-dc8e479295b5

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_ed.hex_60.Thm_DeGiorgi_weakGrad_ae_eq_zero_on_zeroSet
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E}
    (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), u x ≤ k → hw_trunc.weakGrad x = 0 := by
  let w : E → ℝ := positivePartSub u k
  have hcomp :
      ∀ i : Fin d, ∀ᵐ x ∂(volume.restrict Ω), u x ≤ k → hw_trunc.weakGrad x i = 0 := by
    intro i
    have hz := hw_trunc.weakGrad_ae_eq_zero_on_zeroSet hΩ i
    filter_upwards [hz] with x hx huk
    have hwx : w x = 0 := by
      have huxk : u x - k ≤ 0 := by linarith
      simp [w, positivePartSub, max_eq_right huxk]
    exact hx hwx
  filter_upwards [ae_all_iff.2 hcomp] with x hx huk
  ext i
  exact hx i huk
end DeGiorgi
