-- Prove2me | solution 1 for eq_zero_of_zero_cauchy_data
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:39.511238+00:00
-- url     : https://prove2.me/submissions/98b8c48a-0f11-46dc-828f-9edabaa14484

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_41.hex_05.Thm_eq_zero_of_zero_cauchy_data_proof

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {V : Set ℂ} (ψ : ℂ → ℝ)
    (hV : IsOpen V) (hVsub : F '' closedBall 0 rs ⊆ V) (hψ1 : ContDiffOn ℝ 1 ψ V)
    (hψ2 : ContDiffOn ℝ 2 ψ (F '' ball 0 rs))
    (hψH : ∀ z ∈ F '' ball 0 rs, Laplacian.laplacian ψ z + k ^ 2 * ψ z = 0)
    (hd : ∀ z ∈ F '' sphere 0 rs, ψ z = 0 ∧ fderiv ℝ ψ z = 0) :
    ∀ z ∈ F '' ball 0 rs, ψ z = 0 :=
  eq_zero_of_zero_cauchy_data_proof F U hU hDU hF hinj hk hrs ψ hV hVsub hψ1 hψ2 hψH hd
