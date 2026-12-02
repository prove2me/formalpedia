-- Prove2me | solution 1 for DeGiorgi.qualitative_bound_on_tsupport_of_subsolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:56.873169+00:00
-- url     : https://prove2.me/submissions/e3e98fde-4320-4f21-ac72-98e3513d7384

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Theorems.hex_ff.hex_d4.Thm_DeGiorgi_local_ae_bound_on_halfBall_of_subsolution
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_00.hex_5e.Thm_DeGiorgi_hasCompactSupport_of_tsupport_subset_ball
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
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {s : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ N0 : ℝ, 0 < N0 ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
        x ∈ tsupport η → max (u x) 0 ≤ N0 := by
  classical
  let K : Set E := tsupport η
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball (f := η) hη_sub_ball
  have hK_compact : IsCompact K := by
    simpa [K] using hη_comp.isCompact
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    hK_compact.exists_cthickening_subset_open Metric.isOpen_ball hη_sub_ball
  let U : K → Set E := fun y => Metric.ball (y : E) (δ / 2)
  have hU_open : ∀ y : K, IsOpen (U y) := by
    intro y
    exact Metric.isOpen_ball
  have hU_cover : K ⊆ ⋃ y : K, U y := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, by
      change x ∈ Metric.ball x (δ / 2)
      exact Metric.mem_ball_self (show 0 < δ / 2 by positivity)⟩
  obtain ⟨t, ht_cover⟩ := hK_compact.elim_finite_subcover U hU_open hU_cover
  have houter_sub (y : K) : Metric.closedBall (y : E) δ ⊆ Metric.ball (0 : E) 1 := by
    exact (Metric.closedBall_subset_cthickening y.2 δ).trans
      (hδ_sub.trans (Metric.ball_subset_ball hs1))
  have hlocal :
      ∀ y : K,
        ∃ lamStar : ℝ, 0 < lamStar ∧
          ∀ᵐ x ∂(volume.restrict (Metric.ball (y : E) (δ / 2))),
            max (u x) 0 ≤ lamStar := by
    intro y
    exact
      local_ae_bound_on_halfBall_of_subsolution (d := d) hd A
        (u := u) (x₀ := (y : E)) (R := δ) hδ_pos (houter_sub y) hsub hu1
  choose lam hlam_pos hlam_ae using hlocal
  have hall_aux :
      ∀ t' : Finset K,
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
          ∀ y ∈ t', x ∈ Metric.ball (y : E) (δ / 2) → max (u x) 0 ≤ lam y := by
    intro t'
    classical
    induction t' using Finset.induction_on with
    | empty =>
        exact Filter.Eventually.of_forall fun _ y hy => False.elim (by simp at hy)
    | @insert y t hy ih =>
        have hy_sub_ball : Metric.ball (y : E) (δ / 2) ⊆ Metric.ball (0 : E) s := by
          have hhalf_le : δ / 2 ≤ δ := by linarith
          exact (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_cthickening y.2 (δ / 2))).trans
              ((Metric.cthickening_mono hhalf_le K).trans hδ_sub)
        have hy_on_Ω :
            ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
              x ∈ Metric.ball (y : E) (δ / 2) → max (u x) 0 ≤ lam y := by
          have hy_restrict :
              ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)).restrict
                  (Metric.ball (y : E) (δ / 2)),
                max (u x) 0 ≤ lam y := by
            simpa [Measure.restrict_restrict_of_subset hy_sub_ball] using hlam_ae y
          exact (ae_restrict_iff' measurableSet_ball).1 hy_restrict
        filter_upwards [hy_on_Ω, ih] with x hx_y hx_t z hz hzmem
        by_cases hzy : z = y
        · subst hzy
          exact hx_y hzmem
        · exact hx_t z (by simpa [hzy] using hz) hzmem
  let N0 : ℝ := 1 + t.sum fun y => lam y
  have hall :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
        ∀ y ∈ t, x ∈ Metric.ball (y : E) (δ / 2) → max (u x) 0 ≤ lam y :=
    hall_aux t
  refine ⟨N0, by
    dsimp [N0]
    have hsum_nonneg : 0 ≤ t.sum fun y => lam y := by
      exact Finset.sum_nonneg fun y _ => (hlam_pos y).le
    linarith, ?_⟩
  filter_upwards [hall] with x hx_all hxK
  have hx_cover : x ∈ ⋃ y ∈ t, Metric.ball (y : E) (δ / 2) := ht_cover hxK
  rw [Set.mem_iUnion] at hx_cover
  obtain ⟨y, hx_cover⟩ := hx_cover
  rw [Set.mem_iUnion] at hx_cover
  obtain ⟨hy_mem, hxy⟩ := hx_cover
  have hxy_bound : max (u x) 0 ≤ lam y := hx_all y hy_mem hxy
  have hsum_ge : lam y ≤ t.sum fun z => lam z := by
    exact Finset.single_le_sum (fun z _ => (hlam_pos z).le) hy_mem
  have hN0_ge : lam y ≤ N0 := by
    dsimp [N0]
    linarith
  exact hxy_bound.trans hN0_ge
end DeGiorgi
