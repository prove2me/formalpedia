-- Prove2me | solution 1 for DeGiorgi.riesz_kernel_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:41:51.444315+00:00
-- url     : https://prove2.me/submissions/be8bfe6b-2539-4153-9749-e01988b51d1e

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {R : ℝ} (_hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ (1 - (d : ℝ)))
      (Metric.ball (0 : E) R) volume := by
  let g : ℝ → ℝ := fun r => if r < R then r ^ (1 - (d : ℝ)) else 0
  have hag : (fun x : E => ‖x‖ ^ (1 - (d : ℝ))) =ᵐ[volume.restrict (Metric.ball (0 : E) R)]
      (g ∘ (‖·‖)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp only [Function.comp_apply, g, Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [if_pos hx]
  rw [IntegrableOn, integrable_congr hag]
  suffices h : Integrable (fun x : E => g ‖x‖) volume from h.integrableOn
  have h1d : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) • g y) (Set.Ioi 0) := by
    have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
    set h_ind : ℝ → ℝ := (Set.Ioo (0 : ℝ) R).indicator (fun _ => (1 : ℝ))
    have heq : Set.EqOn (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) • g y)
        h_ind (Set.Ioi 0) := by
      intro r hr
      simp only [Set.mem_Ioi] at hr
      simp only [g, smul_eq_mul, h_ind, Set.indicator, Set.mem_Ioo]
      split_ifs with h1 h2
      · rw [hfin, ← Real.rpow_natCast r (d - 1),
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)),
          ← Real.rpow_add hr]
        norm_num
      · next h2 => exact absurd ⟨hr, h1⟩ h2
      · next h1 h2 => exact absurd h2.2 h1
      · simp [mul_zero]
    have h_ind_int : IntegrableOn h_ind (Set.Ioi 0) := by
      apply Integrable.integrableOn
      exact integrable_indicator_iff measurableSet_Ioo |>.mpr (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    exact h_ind_int.congr_fun heq.symm measurableSet_Ioi
  exact (MeasureTheory.integrable_fun_norm_addHaar (μ := volume) (f := g)).mpr h1d
end DeGiorgi
