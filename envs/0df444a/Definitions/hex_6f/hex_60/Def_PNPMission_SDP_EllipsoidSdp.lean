-- Prove2me | Definitions.hex_6f.hex_60.Def_PNPMission_SDP_EllipsoidSdp
-- name    : PNPMission_SDP_EllipsoidSdp
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:23:32.858356+00:00
-- url     : https://prove2.me/theorems/6f60c825-6364-5024-817b-2866f9411e44
-- title:
--   SDP solver work: Ellipsoid Sdp
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidSdp.lean`).
--
--   The level box of the relaxation in the coordinates of the ellipsoid method.
--   A parameter matrix of the affine chart (`SdpAffineChart.lean`) is written as a vector indexed by
--   `Fin (n * n)` through `finProdFinEquiv` (`flat`, `unflat`).
--   * `eval_unflat`: an affine cut on parameter matrices is the affine function
--     `x ↦ ∑ k, flat H.coeff k * x k + H.bias` on these vectors.
--   * `level_box_rational`: if a chart point `U` is weakly feasible with relaxed value at least
--     `t + η` (with `0 < λ ≤ 1` and `λ·(t + η + 3m/400000) ≤ η`), the level test `checkChartLevel Ψ t`
--     accepts every rational point of the open ball of radius `λ/(3m + 3)` (sup norm) around the
--     flattening of `(1 - λ)·U` (`chart_level_box`).
--   * `level_cut_box`: an affine cut that is nonnegative on every matrix accepted by the level test is
--     nonnegative on every real point of the closed ball (`affine_cut_box`).
--   This file asserts nothing about rounding or machines.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidSdp.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
The level box of the relaxation in the coordinates of the ellipsoid method.

A parameter matrix of the affine chart (`SdpAffineChart.lean`) is written as a vector indexed by
`Fin (n * n)` through `finProdFinEquiv` (`flat`, `unflat`).

* `eval_unflat`: an affine cut on parameter matrices is the affine function
  `x ↦ ∑ k, flat H.coeff k * x k + H.bias` on these vectors.
* `level_box_rational`: if a chart point `U` is weakly feasible with relaxed value at least
  `t + η` (with `0 < λ ≤ 1` and `λ·(t + η + 3m/400000) ≤ η`), the level test `checkChartLevel Ψ t`
  accepts every rational point of the open ball of radius `λ/(3m + 3)` (sup norm) around the
  flattening of `(1 - λ)·U` (`chart_level_box`).
* `level_cut_box`: an affine cut that is nonnegative on every matrix accepted by the level test is
  nonnegative on every real point of the closed ball (`affine_cut_box`).

This file asserts nothing about rounding or machines.
-/
import Definitions.hex_10.hex_b6.Def_PNPMission_SDP_EllipsoidBridge
import Definitions.hex_bd.hex_11.Def_PNPMission_SDP_SdpLevelBox

open Matrix
open PNP.Gadget PNP.Semantics
open PNPMission.RationalPsd

namespace PNPMission.BHPZLink.SdpRepair

/-- The matrix whose entries are listed by a vector through `finProdFinEquiv`. -/
def unflat {n : ℕ} {α : Type*} (x : Fin (n * n) → α) : Matrix (Fin n) (Fin n) α :=
  fun i j => x (finProdFinEquiv (i, j))

/-- The entries of a matrix listed through `finProdFinEquiv`. -/
def flat {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α) : Fin (n * n) → α :=
  fun k => M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem flat_apply {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    flat M (finProdFinEquiv (i, j)) = M i j := by
  simp [flat]

theorem sum_flat {n : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin (n * n) → α) :
    ∑ k, f k = ∑ i, ∑ j, f (finProdFinEquiv (i, j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]

theorem eval_unflat {n : ℕ} (H : AffineCut n) (q : Fin (n * n) → ℚ) :
    H.eval (unflat q) = ∑ k, flat H.coeff k * q k + H.bias := by
  unfold AffineCut.eval
  rw [sum_flat (fun k => flat H.coeff k * q k)]
  simp only [flat_apply]
  rfl

/-- The level test accepts every rational point of the ball around the flattening of
`(1 - λ)·U`. -/
theorem level_box_rational {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i))
    (U : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (t η lam : ℚ)
    (hU : weakCheck Ψ (chart U) (chart_symmetric U) = true)
    (hval : t + η ≤ sdpVal ((chart U).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hη : lam * (t + η + 3 / 400000 * (m : ℚ)) ≤ η)
    (q : Fin (3 * m * (3 * m)) → ℚ)
    (hq : (fun k => (q k : ℝ)) ∈ Metric.ball (fun k => (((1 - lam) * flat U k : ℚ) : ℝ))
      ((lam / (3 * (m : ℚ) + 3) : ℚ) : ℝ)) :
    checkChartLevel Ψ t (unflat q) = true := by
  have hρ : (0 : ℝ) < ((lam / (3 * (m : ℚ) + 3) : ℚ) : ℝ) := by
    have : (0 : ℚ) < lam / (3 * (m : ℚ) + 3) := div_pos hl0 (by positivity)
    exact_mod_cast this
  rw [mem_ball_iff_norm, pi_norm_lt_iff hρ] at hq
  apply chart_level_box Ψ hd U t η lam hU hval hl0 hl1 hη
  intro i j
  have hk := hq (finProdFinEquiv (i, j))
  simp only [Pi.sub_apply, Real.norm_eq_abs, flat_apply] at hk
  have h : |q (finProdFinEquiv (i, j)) - (1 - lam) * U i j| < lam / (3 * (m : ℚ) + 3) := by
    exact_mod_cast hk
  exact le_of_lt h

/-- An affine cut that is nonnegative on every matrix accepted by the level test is nonnegative
on every real point of the closed ball around the flattening of `(1 - λ)·U`. -/
theorem level_cut_box {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i))
    (U : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (t η lam : ℚ)
    (hU : weakCheck Ψ (chart U) (chart_symmetric U) = true)
    (hval : t + η ≤ sdpVal ((chart U).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hη : lam * (t + η + 3 / 400000 * (m : ℚ)) ≤ η)
    (H : AffineCut (3 * m))
    (hinside : ∀ V, checkChartLevel Ψ t V = true → 0 ≤ H.eval V) :
    ∀ x ∈ Metric.closedBall (fun k => (((1 - lam) * flat U k : ℚ) : ℝ))
        ((lam / (3 * (m : ℚ) + 3) : ℚ) : ℝ),
      0 ≤ ∑ k, ((flat H.coeff k : ℚ) : ℝ) * x k + (H.bias : ℝ) := by
  have hρ : (0 : ℝ) < ((lam / (3 * (m : ℚ) + 3) : ℚ) : ℝ) := by
    have : (0 : ℚ) < lam / (3 * (m : ℚ) + 3) := div_pos hl0 (by positivity)
    exact_mod_cast this
  apply PNPMission.Ellipsoid.affine_cut_box (flat H.coeff) H.bias _ _ hρ
  intro q hq
  rw [← eval_unflat]
  exact hinside _ (level_box_rational Ψ hd U t η lam hU hval hl0 hl1 hη q hq)

end PNPMission.BHPZLink.SdpRepair


