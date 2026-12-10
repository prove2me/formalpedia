-- Prove2me | solution 1 for SingularityLab.Scalar.budget_focusing_theta_blowup
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-10T18:45:37.518956+00:00
-- url     : https://prove2.me/submissions/48762c67-2770-4950-a428-8737a36272aa

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SingularityLab_Scalar_ThetaExpansion
import Theorems.hex_01.hex_a5.Thm_SingularityLab_Scalar_budget_focusing_first_zero


/-!
# SG-01 §2.3: scalar θ/W bridge

On the region `W > 0` put `θ = d W' / W` (`d > 0`; in the geometric reading `d = n - 1` for a
timelike and `d = n - 2` for a null congruence in `n` spacetime dimensions).  From genuine
second-order differentiability we prove the Riccati identity

`θ' + θ² / d = d W'' / W`.

With the frozen focusing convention `θ' = -θ²/d - ‖σ‖² - ℛ` (`ℛ` a Ricci focusing coefficient,
`‖σ‖² ≥ 0` the shear square) this is equivalent to `W'' = -((ℛ + ‖σ‖²)/d) W`.

**Status of the geometric bridge.**  Everything in this file is an identity / implication between
*scalar* equations.  The Raychaudhuri equation enters only as an explicit hypothesis on real
functions `σsq`, `R`; it is *not* derived here from a connection, a geodesic congruence or a
curvature tensor (no such objects exist in this project yet, see `notes/SG_00_ENV.md`).
Status: "scalar identity proved; geometric bridge pending" (SG-02).

The blow-up `θ → -∞` at the first zero of `W` proved here is a statement about scalar functions.
Only after a bridge identifying `W` with the geometric Jacobi/volume amplitude of a congruence, with
the appropriate boundary conditions, may it be read as a caustic or focal point.  Even then it is
**not** geodesic incompleteness: an individual geodesic can be continued through a caustic.
-/

namespace SingularityLab.Scalar

open Set Filter Topology intervalIntegral



section Bridge

variable {d : ℝ} {W W' W'' : ℝ → ℝ} {t : ℝ}









/-- If `W t₀ = 0`, `W > 0` just before `t₀` and `W' t₀ < 0`, then `θ = d W'/W → -∞` as
`t → t₀⁻` (`d > 0`).  Scalar blow-up only (geometric reading pending, see module docstring);
not geodesic incompleteness. -/
private 
theorem expansion_tendsto_atBot {t₀ : ℝ} (hd : 0 < d)
    (hWc : ContinuousAt W t₀) (hW'c : ContinuousAt W' t₀)
    (hzero : W t₀ = 0) (hneg : W' t₀ < 0) (hposl : ∀ᶠ s in 𝓝[<] t₀, 0 < W s) :
    Tendsto (expansion d W W') (𝓝[<] t₀) atBot := by
  have hnum : Tendsto (fun s => d * W' s) (𝓝[<] t₀) (𝓝 (d * W' t₀)) :=
    ((hW'c.const_mul d).tendsto).mono_left nhdsWithin_le_nhds
  have hden : Tendsto W (𝓝[<] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hposl⟩
    rw [← hzero]
    exact hWc.tendsto.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun s => (W s)⁻¹) (𝓝[<] t₀) atTop := tendsto_inv_nhdsGT_zero.comp hden
  have hC : d * W' t₀ < 0 := mul_neg_of_pos_of_neg hd hneg
  have := hnum.neg_mul_atTop hC hinv
  refine this.congr fun s => ?_
  simp only [expansion, div_eq_mul_inv]

end Bridge

section Focusing

variable {d T κ : ℝ} {W W' W'' a σsq R : ℝ → ℝ}





end Focusing

end SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral
open SingularityLab.Scalar
variable {d T κ : ℝ} {W W' W'' a σsq R : ℝ → ℝ}
open SingularityLab.Scalar in
theorem solution (hd : 0 < d)
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    (hbudget : ∫ t in (0)..T, a t < κ) (hlen : 1 ≤ (κ - ∫ t in (0)..T, a t) * T) :
    ∃ t₀ ∈ Ioc 0 T, W t₀ = 0 ∧ (∀ s ∈ Ico 0 t₀, 0 < W s) ∧
      Tendsto (expansion d W W') (𝓝[<] t₀) atBot := by
  obtain ⟨t₀, ht₀, hWt₀, hpos, hW't₀⟩ :=
    budget_focusing_first_zero hW hW' hW''c ha_cont ha_nonneg hW0 hW'0 hcmp hbudget hlen
  refine ⟨t₀, ht₀, hWt₀, hpos, ?_⟩
  have hgap : 0 < κ - ∫ s in (0)..T, a s := by linarith
  have hposl : ∀ᶠ s in 𝓝[<] t₀, 0 < W s := by
    filter_upwards [Ioo_mem_nhdsLT ht₀.1] with s hs
    exact hpos s ⟨hs.1.le, hs.2⟩
  exact expansion_tendsto_atBot hd (hW t₀).continuousAt (hW' t₀).continuousAt hWt₀
    (by linarith) hposl
