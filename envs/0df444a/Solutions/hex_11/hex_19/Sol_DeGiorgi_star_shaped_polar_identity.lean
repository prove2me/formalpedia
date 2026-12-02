-- Prove2me | solution 1 for DeGiorgi.star_shaped_polar_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:43:36.165352+00:00
-- url     : https://prove2.me/submissions/c27cf80f-aa1d-436b-a078-69529a1d9653

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Theorems.hex_20.hex_0d.Thm_DeGiorgi_polar_identity_ball

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ Metric.ball (0 : E) R)
    {f : E → ℝ} (hf : IntegrableOn (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
      (Metric.ball (0 : E) R) volume) :
    ∫ ω in Set.univ,
      (∫ s in Set.Ioo (0 : ℝ) (2 * R),
        (Metric.ball (0 : E) R).indicator (fun y => f y) (x + s • (ω : E)))
      ∂(volume : Measure E).toSphere =
    ∫ y in Metric.ball (0 : E) R, f y * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
  set B := Metric.ball (0 : E) R
  set g : E → ℝ := fun z => B.indicator (fun y => f y) (x + z)
  have hpolar := polar_identity_ball (show (0 : ℝ) < 2 * R by linarith)
    (f := g) (hf := by
      have heq : (fun z => g z * ‖z‖ ^ (1 - (d : ℝ))) =ᵐ[volume.restrict (Metric.ball 0 (2*R))]
          (fun z => B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ))) (x + z)) := by
        filter_upwards with z
        simp only [g, Set.indicator]
        split_ifs with h
        · congr 1
          congr 1
          show ‖z‖ = ‖(x + z) - x‖
          abel_nf
        · simp
      rw [IntegrableOn, integrable_congr heq]
      apply Integrable.integrableOn
      set F := B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
      have hF_int : Integrable F volume := (integrable_indicator_iff measurableSet_ball).mpr hf
      rw [show (fun z => F (x + z)) = F ∘ (· + x) from by ext z; rw [add_comm]; rfl]
      exact (measurePreserving_add_right volume x).integrable_comp_of_integrable hF_int)
  have hRHS : ∫ z in Metric.ball (0 : E) (2 * R), g z * ‖z‖ ^ (1 - (d : ℝ)) ∂volume =
      ∫ y in B, f y * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
    have hx_norm : ‖x‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hx
    have hfun_eq : ∀ z, g z * ‖z‖ ^ (1 - (d : ℝ)) =
        B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ))) (x + z) := by
      intro z
      simp only [g, Set.indicator]
      split_ifs with h
      · congr 1
        show ‖z‖ ^ (1 - (d : ℝ)) = ‖x + z - x‖ ^ (1 - (d : ℝ))
        congr 1
        abel_nf
      · ring
    conv_lhs =>
      arg 2
      ext z
      rw [hfun_eq]
    set h : E → ℝ := B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
    calc ∫ z in Metric.ball (0 : E) (2 * R), h (x + z) ∂volume
        = ∫ z, h (x + z) ∂volume := by
          rw [← integral_indicator measurableSet_ball]
          apply integral_congr_ae
          filter_upwards with z
          simp only [Set.indicator]
          split_ifs with hz
          · rfl
          · simp only [h, Set.indicator]
            split_ifs with hb
            · exfalso
              apply hz
              simp only [B, Metric.mem_ball, dist_zero_right] at hb ⊢
              calc ‖z‖ ≤ ‖x + z‖ + ‖x‖ := by
                    calc ‖z‖ = ‖(x + z) + (-x)‖ := by abel_nf
                      _ ≤ ‖x + z‖ + ‖-x‖ := norm_add_le _ _
                      _ = ‖x + z‖ + ‖x‖ := by rw [norm_neg]
                _ < R + R := add_lt_add hb hx_norm
                _ = 2 * R := by ring
            · rfl
      _ = ∫ y, h y ∂volume := by
          rw [show (fun z => h (x + z)) = (fun z => h (z + x)) from by ext z; rw [add_comm]]
          exact integral_add_right_eq_self _ x
      _ = ∫ y in B, f y * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
          exact integral_indicator measurableSet_ball
  calc ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R), B.indicator (fun y => f y) (x + s • (ω : E)))
        ∂(volume : Measure E).toSphere
      = ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R), g (s • (ω : E)))
        ∂(volume : Measure E).toSphere := by rfl
    _ = ∫ z in Metric.ball (0 : E) (2 * R), g z * ‖z‖ ^ (1 - (d : ℝ)) ∂volume :=
        hpolar
    _ = ∫ y in B, f y * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := hRHS
end DeGiorgi
