-- Prove2me | solution 1 for DeGiorgi.weighted_absorb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:13:22.630162+00:00
-- url     : https://prove2.me/submissions/81db00a2-db55-4242-ad77-eff578d0b67e

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_d7.hex_39.Thm_DeGiorgi_weighted_pointwise_core
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Quad M η ζ ψ ψd : α → ℝ} {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hcore :
      ∫ x, η x ^ 2 * ψd x * Quad x ∂μ ≤
        ∫ x, 2 * |η x| * |ψ x| * ζ x * |M x| ∂μ)
    (hcoeff : ∀ᵐ x ∂μ, |M x| ^ 2 ≤ Λ * Quad x)
    (hψd_pos : ∀ᵐ x ∂μ, 0 < ψd x)
    (hleft_int : Integrable (fun x => η x ^ 2 * ψd x * Quad x) μ)
    (hcross_int : Integrable (fun x => 2 * |η x| * |ψ x| * ζ x * |M x|) μ)
    (hbound_int : Integrable (fun x => ζ x ^ 2 * (|ψ x| ^ 2 / ψd x)) μ) :
    ∫ x, η x ^ 2 * ψd x * Quad x ∂μ ≤
      4 * Λ * ∫ x, ζ x ^ 2 * (|ψ x| ^ 2 / ψd x) ∂μ := by
  have hupper_pt :
      ∀ᵐ x ∂μ,
        2 * |η x| * |ψ x| * ζ x * |M x| ≤
          (1 / 2 : ℝ) * η x ^ 2 * ψd x * Quad x +
            2 * Λ * ζ x ^ 2 * (|ψ x| ^ 2 / ψd x) := by
    filter_upwards [hcoeff, hψd_pos] with x hx hψx
    simpa using weighted_pointwise_core (η := |η x|) hΛ hψx hx
  have hupper_int :
      Integrable
        (fun x =>
          (1 / 2 : ℝ) * η x ^ 2 * ψd x * Quad x +
            2 * Λ * ζ x ^ 2 * (|ψ x| ^ 2 / ψd x)) μ := by
    exact ((hleft_int.const_mul (1 / 2 : ℝ)).add (hbound_int.const_mul (2 * Λ))).congr
      (Filter.Eventually.of_forall fun x => by dsimp; ring)
  have hcross_bound :
      ∫ x, 2 * |η x| * |ψ x| * ζ x * |M x| ∂μ ≤
        ∫ x, (1 / 2 : ℝ) * η x ^ 2 * ψd x * Quad x +
          2 * Λ * ζ x ^ 2 * (|ψ x| ^ 2 / ψd x) ∂μ := by
    exact integral_mono_ae hcross_int hupper_int hupper_pt
  have hsplit :
      ∫ x, (1 / 2 : ℝ) * η x ^ 2 * ψd x * Quad x +
          2 * Λ * ζ x ^ 2 * (|ψ x| ^ 2 / ψd x) ∂μ =
        (1 / 2 : ℝ) * ∫ x, η x ^ 2 * ψd x * Quad x ∂μ +
          2 * Λ * ∫ x, ζ x ^ 2 * (|ψ x| ^ 2 / ψd x) ∂μ := by
    have hrewrite :
        (fun x =>
          (1 / 2 : ℝ) * η x ^ 2 * ψd x * Quad x +
            2 * Λ * ζ x ^ 2 * (|ψ x| ^ 2 / ψd x)) =
          (fun x =>
            ((1 / 2 : ℝ) * (η x ^ 2 * ψd x * Quad x)) +
              ((2 * Λ) * (ζ x ^ 2 * (|ψ x| ^ 2 / ψd x)))) := by
      funext x
      ring
    rw [hrewrite,
      integral_add (hleft_int.const_mul (1 / 2 : ℝ)) (hbound_int.const_mul (2 * Λ))]
    rw [integral_const_mul, integral_const_mul]
  have hmain :
      ∫ x, η x ^ 2 * ψd x * Quad x ∂μ ≤
        (1 / 2 : ℝ) * ∫ x, η x ^ 2 * ψd x * Quad x ∂μ +
          2 * Λ * ∫ x, ζ x ^ 2 * (|ψ x| ^ 2 / ψd x) ∂μ := by
    calc
      ∫ x, η x ^ 2 * ψd x * Quad x ∂μ
          ≤ ∫ x, 2 * |η x| * |ψ x| * ζ x * |M x| ∂μ := hcore
      _ ≤ ∫ x, (1 / 2 : ℝ) * η x ^ 2 * ψd x * Quad x +
            2 * Λ * ζ x ^ 2 * (|ψ x| ^ 2 / ψd x) ∂μ := hcross_bound
      _ = (1 / 2 : ℝ) * ∫ x, η x ^ 2 * ψd x * Quad x ∂μ +
            2 * Λ * ∫ x, ζ x ^ 2 * (|ψ x| ^ 2 / ψd x) ∂μ := hsplit
  linarith
end DeGiorgi
