-- Prove2me | solution 1 for WassMMSE.FW.eq_6_8
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T20:45:56.340091+00:00
-- url     : https://prove2.me/submissions/ed033b1e-70a7-4593-8c59-da884a29db32

import Mathlib
import Definitions.hex_02.hex_2f.Def_WassMMSE_FW_Setting

open scoped RealInnerProductSpace
open WassMMSE.FW

open scoped RealInnerProductSpace


theorem solution
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (hS : IsBlockFeasibleSet S Sk) (_hf : IsConvexDiffObjective S f)
    (hF : IsInexactOracle S f F δ)
    {α : ℝ} (hα : IsStronglyConvexWrt S Sk f α) {s : BlockSpace K d} (hs : s ∈ S)
    (hgrad : ∀ k : Fin K, gradient f s k ≠ 0) :
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, δ * θ < 1 → ∀ m : ℝ, (∀ k : Fin K, m ≤ ‖gradient f s k‖) →
      α / 2 * ‖F s - s‖ ^ 2 * m * (δ * θ * (1 - θ) / (1 - δ * θ)) ≤ fwGap f F s := by
  intro θ hθ hden m hm
  let g := gradient f s
  let D := F s-s
  let c := θ*(1-θ)*(α/2)
  let z : BlockSpace K d := WithLp.toLp 2 fun k =>
    (1-θ) • s k + (1-(1-θ)) • F s k
      - ((1-θ)*(1-(1-θ))*(α/2)*‖s k-F s k‖^2) • (‖g k‖⁻¹ • g k)
  have hz : z ∈ S := by
    rw [hS.1]
    change ∀ k, z k ∈ Sk k
    intro k
    exact hα.2 s hs (F s) (hF.2.2 s hs).1 (1-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ k
  have hscalar (k : Fin K) : ⟪(z-s) k, g k⟫ =
      θ * ⟪D k,g k⟫ - c*(‖D k‖^2*‖g k‖) := by
    have hd : D k = F s k-s k := rfl
    have hsq : ‖s k-F s k‖ = ‖D k‖ := by rw [hd, norm_sub_rev]
    have hn : ‖g k‖ ≠ 0 := norm_ne_zero_iff.mpr (hgrad k)
    have hreo : (z-s) k = θ • D k - (c*‖D k‖^2) • (‖g k‖⁻¹ • g k) := by
      change (1-θ) • s k + (1-(1-θ)) • F s k
        - ((1-θ)*(1-(1-θ))*(α/2)*‖s k-F s k‖^2) • (‖g k‖⁻¹ • g k) - s k = _
      rw [hsq, hd, show 1-(1-θ)=θ by ring,
        show (1-θ)*θ*(α/2)=c by dsimp [c]; ring]
      module
    rw [hreo, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have he : ⟪z-s,g⟫ =
      θ*⟪D,g⟫-c*(∑ k : Fin K, ‖D k‖^2*‖g k‖) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp_rw [hscalar]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hprod : m*‖D‖^2 ≤ ∑ k : Fin K, ‖D k‖^2*‖g k‖ := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hm k) (sq_nonneg ‖D k‖)
  have hor := (hF.2.2 s hs).2 z hz
  change ⟪D,g⟫ ≤ δ*⟪z-s,g⟫ at hor
  rw [he] at hor
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (by linarith [hα.1])
  have hscale := mul_le_mul_of_nonneg_left hprod (mul_nonneg hF.1 hc)
  have hb : δ*c*(m*‖D‖^2) ≤ (-⟪D,g⟫)*(1-δ*θ) := by nlinarith only [hor,hscale]
  have heq : α/2*‖D‖^2*m*(δ*θ*(1-θ)/(1-δ*θ)) =
      (δ*c*(m*‖D‖^2))/(1-δ*θ) := by dsimp [c]; ring
  change α/2*‖D‖^2*m*(δ*θ*(1-θ)/(1-δ*θ)) ≤ -⟪D,g⟫
  rw [heq, div_le_iff₀ (sub_pos.mpr hden)]
  exact hb


#print axioms solution
