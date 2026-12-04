-- Prove2me | Definitions.hex_10.hex_b6.Def_PNPMission_SDP_EllipsoidBridge
-- name    : PNPMission_SDP_EllipsoidBridge
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:21:21.470536+00:00
-- url     : https://prove2.me/theorems/10b6c264-5c05-5f85-91f6-01bdfc0b710c
-- title:
--   SDP solver work: Ellipsoid Bridge
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidBridge.lean`).
--
--   Links between rational cuts and the real ellipsoid method.
--   * `nonneg_on_box_of_rational`: a continuous function that is nonnegative at the rational points
--     of an open ball is nonnegative on the closed ball (density of the rationals).
--   * `affine_cut_box`: in particular, a rational affine function nonnegative at the rational points of
--     `ball b ρ` is nonnegative on `closedBall b ρ`.
--   * `halfspace_of_cut`: if an affine cut `w ⬝ᵥ x + β ≥ 0` fails at the centre `c`
--     (`w ⬝ᵥ c + β ≤ 0`), every point that satisfies it lies in the half-space
--     `(-w) ⬝ᵥ (x - c) ≤ 0` used by `cut_subset`.
--   * `vecMul_ne_zero_of_det`, `det_invariant`: if the first matrix is invertible and every cut direction is
--     nonzero, every matrix of the sequence is invertible and every cut is nondegenerate
--     (`a n ᵥ* L n ≠ 0`), as required by `cut_subset` and `ellipsoid_iterations_box`.
--   This file asserts nothing about rounding or machines.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidBridge.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Links between rational cuts and the real ellipsoid method.

* `nonneg_on_box_of_rational`: a continuous function that is nonnegative at the rational points
  of an open ball is nonnegative on the closed ball (density of the rationals).
* `affine_cut_box`: in particular, a rational affine function nonnegative at the rational points of
  `ball b ρ` is nonnegative on `closedBall b ρ`.
* `halfspace_of_cut`: if an affine cut `w ⬝ᵥ x + β ≥ 0` fails at the centre `c`
  (`w ⬝ᵥ c + β ≤ 0`), every point that satisfies it lies in the half-space
  `(-w) ⬝ᵥ (x - c) ≤ 0` used by `cut_subset`.
* `vecMul_ne_zero_of_det`, `det_invariant`: if the first matrix is invertible and every cut direction is
  nonzero, every matrix of the sequence is invertible and every cut is nondegenerate
  (`a n ᵥ* L n ≠ 0`), as required by `cut_subset` and `ellipsoid_iterations_box`.

This file asserts nothing about rounding or machines.
-/
import Definitions.hex_65.hex_1f.Def_PNPMission_SDP_EllipsoidBox

open Matrix MeasureTheory

namespace PNPMission.Ellipsoid

theorem nonneg_on_box_of_rational {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (b : ι → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hq : ∀ q : ι → ℚ, (fun i => (q i : ℝ)) ∈ Metric.ball b ρ → 0 ≤ f (fun i => (q i : ℝ))) :
    ∀ x ∈ Metric.closedBall b ρ, 0 ≤ f x := by
  have hd : DenseRange (fun q : ι → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ : ι => (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q : ℝ))))
  have hsub : Metric.ball b ρ ⊆
      closure (Metric.ball b ρ ∩ Set.range (fun q : ι → ℚ => fun i => (q i : ℝ))) :=
    Dense.open_subset_closure_inter hd Metric.isOpen_ball
  have hclosed : IsClosed {x : ι → ℝ | 0 ≤ f x} := isClosed_le continuous_const hf
  have hDB : Metric.ball b ρ ∩ Set.range (fun q : ι → ℚ => fun i => (q i : ℝ)) ⊆
      {x : ι → ℝ | 0 ≤ f x} := by
    rintro x ⟨hx, ⟨q, rfl⟩⟩
    exact hq q hx
  have hall : closure (Metric.ball b ρ) ⊆ {x : ι → ℝ | 0 ≤ f x} :=
    closure_minimal (hsub.trans (closure_minimal hDB hclosed)) hclosed
  intro x hx
  rw [← closure_ball b hρ.ne'] at hx
  exact hall hx

theorem affine_cut_box {ι : Type*} [Fintype ι] (w : ι → ℚ) (β : ℚ) (b : ι → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ)
    (hq : ∀ q : ι → ℚ, (fun i => (q i : ℝ)) ∈ Metric.ball b ρ → 0 ≤ ∑ i, w i * q i + β) :
    ∀ x ∈ Metric.closedBall b ρ, 0 ≤ ∑ i, (w i : ℝ) * x i + (β : ℝ) := by
  apply nonneg_on_box_of_rational (fun x => ∑ i, (w i : ℝ) * x i + (β : ℝ)) (by fun_prop) b ρ hρ
  intro q hqb
  have h := hq q hqb
  show 0 ≤ ∑ i, (w i : ℝ) * (q i : ℝ) + (β : ℝ)
  have h' : (0 : ℝ) ≤ ((∑ i, w i * q i + β : ℚ) : ℝ) := Rat.cast_nonneg.mpr h
  push_cast at h'
  exact h'

theorem halfspace_of_cut {k : ℕ} (w c x : Fin k → ℝ) (β : ℝ) (hc : w ⬝ᵥ c + β ≤ 0)
    (hx : 0 ≤ w ⬝ᵥ x + β) : (-w) ⬝ᵥ (x - c) ≤ 0 := by
  rw [neg_dotProduct, dotProduct_sub]
  linarith

theorem vecMul_ne_zero_of_det {k : ℕ} (a : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ) (hL : L.det ≠ 0)
    (ha : a ≠ 0) : a ᵥ* L ≠ 0 := by
  intro h
  apply ha
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
  calc a = a ᵥ* (L * L⁻¹) := by rw [Matrix.mul_nonsing_inv (A := L) hu, Matrix.vecMul_one]
    _ = a ᵥ* L ᵥ* L⁻¹ := by rw [Matrix.vecMul_vecMul]
    _ = 0 := by rw [h, Matrix.zero_vecMul]

theorem det_nextMatrix_ne_zero {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℝ)
    (L : Matrix (Fin k) (Fin k) ℝ) (hL : L.det ≠ 0) (hg : a ᵥ* L ≠ 0) :
    (nextMatrix k a L).det ≠ 0 := by
  have hd : (1 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨hα, -⟩ := alpha_spec (k : ℝ) hd
  unfold nextMatrix
  rw [Matrix.det_mul, det_stepMatrix (by omega) _ _ hα.ne' _ (unitCut_norm _ hg)]
  have hk0 : (k : ℝ) ≠ 0 := by intro h; rw [h] at hd; linarith
  have hk1 : (k : ℝ) + 1 ≠ 0 := by intro h; linarith
  exact mul_ne_zero hL (mul_ne_zero (pow_ne_zero _ hα.ne') (div_ne_zero hk0 hk1))

/-- If the first matrix is invertible and every cut direction is nonzero, every matrix of the
sequence is invertible and every cut is nondegenerate. -/
theorem det_invariant {k : ℕ} (hk : 2 ≤ k) (c a : ℕ → Fin k → ℝ)
    (L : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (hnext : ∀ n, c (n + 1) = nextCenter k (c n) (a n) (L n) ∧
      L (n + 1) = nextMatrix k (a n) (L n))
    (ha : ∀ n, a n ≠ 0) (hL0 : (L 0).det ≠ 0) :
    ∀ n, (L n).det ≠ 0 ∧ a n ᵥ* L n ≠ 0 := by
  intro n
  induction n with
  | zero => exact ⟨hL0, vecMul_ne_zero_of_det (a 0) (L 0) hL0 (ha 0)⟩
  | succ n ih =>
    have hdet : (L (n + 1)).det ≠ 0 := by
      rw [(hnext n).2]
      exact det_nextMatrix_ne_zero hk (a n) (L n) ih.1 ih.2
    exact ⟨hdet, vecMul_ne_zero_of_det (a (n + 1)) (L (n + 1)) hdet (ha (n + 1))⟩

end PNPMission.Ellipsoid


