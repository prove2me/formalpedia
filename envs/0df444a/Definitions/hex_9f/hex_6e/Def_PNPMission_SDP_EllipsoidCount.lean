-- Prove2me | Definitions.hex_9f.hex_6e.Def_PNPMission_SDP_EllipsoidCount
-- name    : PNPMission_SDP_EllipsoidCount
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:19:20.469975+00:00
-- url     : https://prove2.me/theorems/9f6eb6a9-a2d0-5a58-bc26-817ada03d608
-- title:
--   SDP solver work: Ellipsoid Count
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidCount.lean`).
--
--   The number of central-cut steps, over the reals.
--   * `steps_bound`: if `0 < V ≤ exp(N·(-1/(2(k + 1))))·W`, then `N ≤ 2(k + 1)·log(W/V)`.
--   * `steps_bound_volume`: the same for measures `w n` that shrink by `exp(-1/(2(k + 1)))` at
--     every step and stay at least `V`, with `0 < V < ∞` and `w 0 < ∞`.
--   * `cut_invariant`: a set `K` contained in the first ellipsoid and in every cut half-space is
--     contained in every ellipsoid of the sequence (`cut_subset`).
--   * `ellipsoid_iterations`: for a sequence of central-cut steps in dimension `k ≥ 2` whose
--     ellipsoids all contain a set `K` of positive finite measure, the number `N` of steps satisfies
--     `N ≤ 2(k + 1)·log(vol(E₀)/vol(K))`.
--   This file asserts nothing about rational arithmetic, rounding or machines.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidCount.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
The number of central-cut steps, over the reals.

* `steps_bound`: if `0 < V ≤ exp(N·(-1/(2(k + 1))))·W`, then `N ≤ 2(k + 1)·log(W/V)`.
* `steps_bound_volume`: the same for measures `w n` that shrink by `exp(-1/(2(k + 1)))` at
  every step and stay at least `V`, with `0 < V < ∞` and `w 0 < ∞`.
* `cut_invariant`: a set `K` contained in the first ellipsoid and in every cut half-space is
  contained in every ellipsoid of the sequence (`cut_subset`).
* `ellipsoid_iterations`: for a sequence of central-cut steps in dimension `k ≥ 2` whose
  ellipsoids all contain a set `K` of positive finite measure, the number `N` of steps satisfies
  `N ≤ 2(k + 1)·log(vol(E₀)/vol(K))`.

This file asserts nothing about rational arithmetic, rounding or machines.
-/
import Definitions.hex_69.hex_2b.Def_PNPMission_SDP_EllipsoidMethod

open Matrix MeasureTheory

namespace PNPMission.Ellipsoid

theorem steps_bound (k N : ℕ) (V W : ℝ) (hV : 0 < V)
    (h : V ≤ Real.exp ((N : ℝ) * (-1 / (2 * ((k : ℝ) + 1)))) * W) :
    (N : ℝ) ≤ 2 * ((k : ℝ) + 1) * Real.log (W / V) := by
  have hE := Real.exp_pos ((N : ℝ) * (-1 / (2 * ((k : ℝ) + 1))))
  have hW : 0 < W := by
    rcases le_or_gt W 0 with hw | hw
    · have := mul_le_mul_of_nonneg_left hw hE.le
      linarith
    · exact hw
  have hk : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have h1 : V / W ≤ Real.exp ((N : ℝ) * (-1 / (2 * ((k : ℝ) + 1)))) := by
    rw [div_le_iff₀ hW]
    exact h
  have h2 := Real.log_le_log (div_pos hV hW) h1
  rw [Real.log_exp, Real.log_div hV.ne' hW.ne'] at h2
  rw [Real.log_div hW.ne' hV.ne']
  have h3 : (N : ℝ) * (-1 / (2 * ((k : ℝ) + 1))) * (2 * ((k : ℝ) + 1)) = -(N : ℝ) := by
    rw [mul_assoc, div_mul_cancel₀ (-1 : ℝ) hk.ne']
    ring
  have h4 := mul_le_mul_of_nonneg_right h2 hk.le
  rw [h3] at h4
  nlinarith

theorem steps_bound_volume (k : ℕ) (w : ℕ → ENNReal) (V : ENNReal)
    (hstep : ∀ n, w (n + 1) ≤ ENNReal.ofReal (Real.exp (-1 / (2 * ((k : ℝ) + 1)))) * w n)
    (hw0 : w 0 ≠ ⊤) (hV0 : V ≠ 0) (hVtop : V ≠ ⊤) (N : ℕ) (hVN : V ≤ w N) :
    (N : ℝ) ≤ 2 * ((k : ℝ) + 1) * Real.log ((w 0).toReal / V.toReal) := by
  have h1 := volume_iterate _ w hstep N
  rw [ofReal_exp_pow] at h1
  have h2 := hVN.trans h1
  have hne : ENNReal.ofReal (Real.exp ((N : ℝ) * (-1 / (2 * ((k : ℝ) + 1))))) * w 0 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw0
  have h3 := ENNReal.toReal_mono hne h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3
  exact steps_bound k N V.toReal (w 0).toReal (ENNReal.toReal_pos hV0 hVtop) h3

/-- A set contained in the first ellipsoid and in every cut half-space is contained in every
ellipsoid of the sequence. -/
theorem cut_invariant {k : ℕ} (hk : 2 ≤ k) (c a : ℕ → Fin k → ℝ)
    (L : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (hnext : ∀ n, c (n + 1) = nextCenter k (c n) (a n) (L n) ∧
      L (n + 1) = nextMatrix k (a n) (L n))
    (hg : ∀ n, a n ᵥ* L n ≠ 0) (K : Set (Fin k → ℝ)) (hK0 : K ⊆ ell (c 0) (L 0))
    (hcut : ∀ n, K ⊆ {x | a n ⬝ᵥ (x - c n) ≤ 0}) :
    ∀ n, K ⊆ ell (c n) (L n) := by
  intro n
  induction n with
  | zero => exact hK0
  | succ n ih =>
    rw [(hnext n).1, (hnext n).2]
    exact (Set.subset_inter ih (hcut n)).trans (cut_subset hk (c n) (a n) (L n) (hg n))

/-- The number of central-cut steps whose ellipsoids all contain a set of positive finite
measure. -/
theorem ellipsoid_iterations {k : ℕ} (hk : 2 ≤ k) (c a : ℕ → Fin k → ℝ)
    (L : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (hnext : ∀ n, c (n + 1) = nextCenter k (c n) (a n) (L n) ∧
      L (n + 1) = nextMatrix k (a n) (L n))
    (hg : ∀ n, a n ᵥ* L n ≠ 0) (K : Set (Fin k → ℝ)) (hK : ∀ n, K ⊆ ell (c n) (L n))
    (hV0 : volume K ≠ 0) (hVtop : volume K ≠ ⊤) (h0 : volume (ell (c 0) (L 0)) ≠ ⊤) (N : ℕ) :
    (N : ℝ) ≤ 2 * ((k : ℝ) + 1) *
      Real.log ((volume (ell (c 0) (L 0))).toReal / (volume K).toReal) := by
  have hstep : ∀ n, volume (ell (c (n + 1)) (L (n + 1))) ≤
      ENNReal.ofReal (Real.exp (-1 / (2 * ((k : ℝ) + 1)))) * volume (ell (c n) (L n)) := by
    intro n
    rw [(hnext n).1, (hnext n).2]
    exact volume_next hk (c n) (a n) (L n) (hg n)
  exact steps_bound_volume k (fun n => volume (ell (c n) (L n))) (volume K) hstep h0 hV0
    hVtop N (measure_mono (hK N))

end PNPMission.Ellipsoid


