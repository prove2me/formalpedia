-- Prove2me | Definitions.hex_d6.hex_e2.Def_Chemotaxis_Paper1_WaveLemma42LowerBarrierBounds
-- name    : Chemotaxis_Paper1_WaveLemma42LowerBarrierBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:38.463645+00:00
-- url     : https://prove2.me/theorems/d6e2a1d6-9a3d-53d2-803a-851892efbe76
-- title:
--   Ordering of lower barriers and the plateau height bound
-- statement:
--   Let $b$ denote the raw lower barrier, $b_{\mathrm p}$ its plateau version, and $x_+$ the plateau junction. If $\kappa>0$, $\widetilde\kappa-\kappa>0$, and $D>0$, then $b(x)\le b_{\mathrm p}(x)$ for every $x\in\mathbb R$. For a profile $u$ in the prescribed nonincreasing wave class with lower pinning $b(x)\le u(x)$ at every $x$, one has $b_{\mathrm p}(x)\le u(x)$ at every $x\in\mathbb R$. If $\kappa>0$, $\widetilde\kappa-\kappa>0$, $D\ge1$, and $M\ge1$, then
--   $$
--   e^{-\kappa x_+}\le M.
--   $$
--
--   These auxiliary comparisons place the plateau barrier between the raw lower barrier and the pinned nonincreasing profile, and bound the exponential height at the junction by the allowed upper amplitude.
-- source:
--   Chemotaxis/Paper1/WaveLemma42LowerBarrierBounds.lean, lines 32-109, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_4f.hex_10.Def_Chemotaxis_Paper1_WaveRotheSchauder
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Filter Topology
noncomputable section
lemma lowerBarrierRaw_le_plateau
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD : 0 < D) (x : ℝ) :
    lowerBarrierRaw κ κtilde D x ≤ lowerBarrierPlateau κ κtilde D x := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
    have hmono : MonotoneOn (lowerBarrierRaw κ κtilde D)
        (Set.Iic (lowerBarrierXPlus κ κtilde D)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      · exact (lowerBarrierRaw_continuous κ κtilde D).continuousOn
      · intro y _hy
        exact (lowerBarrierRaw_hasDerivAt κ κtilde D y).differentiableAt
          |>.differentiableWithinAt
      · intro y hy
        have hyle : y ≤ lowerBarrierXPlus κ κtilde D := by
          exact le_of_lt (by simpa using hy)
        exact lowerBarrierRaw_deriv_nonneg_of_le_xplus hκ hgap hD hyle
    exact hmono hx (by simp) hx
  · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt]
lemma plateau_le_of_lowerPinnedRaw
    {κ M κtilde D : ℝ} {u : ℝ → ℝ}
    (hu : InLowerPinnedMonotoneTrap κ M (lowerBarrierRaw κ κtilde D) u)
    (x : ℝ) :
    lowerBarrierPlateau κ κtilde D x ≤ u x := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
    exact le_trans (hu.lower (lowerBarrierXPlus κ κtilde D))
      (hu.bare.antitone hx)
  · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt]
    exact hu.lower x
lemma lowerBarrierExpXPlus_le_one_of_one_le_D
    {κ κtilde D M : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD1 : 1 ≤ D) (hM1 : 1 ≤ M) :
    Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ M := by
  have hκtilde_pos : 0 < κtilde := by linarith
  have hargpos : 0 < κtilde * D / κ := by positivity
  have hκ_le : κ ≤ κtilde * D := by
    have hκ_le_κtilde : κ ≤ κtilde := by linarith
    calc
      κ ≤ κtilde := hκ_le_κtilde
      _ = κtilde * 1 := by ring
      _ ≤ κtilde * D := mul_le_mul_of_nonneg_left hD1 hκtilde_pos.le
  have harg_ge_one : 1 ≤ κtilde * D / κ := by
    rw [le_div_iff₀ hκ]
    simpa [one_mul] using hκ_le
  have hlog_nonneg : 0 ≤ Real.log (κtilde * D / κ) :=
    Real.log_nonneg harg_ge_one
  have hxplus_nonneg : 0 ≤ lowerBarrierXPlus κ κtilde D := by
    unfold lowerBarrierXPlus
    exact div_nonneg hlog_nonneg hgap.le
  have hexp_le_one :
      Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ 1 := by
    have hle0 : -κ * lowerBarrierXPlus κ κtilde D ≤ 0 := by
      nlinarith [mul_nonneg hκ.le hxplus_nonneg]
    exact Real.exp_le_one_iff.mpr hle0
  exact le_trans hexp_le_one hM1
end
end Chemotaxis.Paper1
end


