-- Prove2me | Definitions.hex_69.hex_2b.Def_PNPMission_SDP_EllipsoidMethod
-- name    : PNPMission_SDP_EllipsoidMethod
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:14:57.003918+00:00
-- url     : https://prove2.me/theorems/692bfc18-66ae-5a06-af22-bb9860aea6fc
-- title:
--   SDP solver work: Ellipsoid Method
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidMethod.lean`).
--
--   The central-cut ellipsoid step in general position, over the reals.
--   An ellipsoid is `ell c L = {c + L v : v ⬝ᵥ v ≤ 1}` for a centre `c` and a matrix `L`. A cut through
--   the centre is the half-space `{x : a ⬝ᵥ (x - c) ≤ 0}`. In the coordinates `v`, the cut is
--   `(a ᵥ* L) ⬝ᵥ v ≤ 0`; with `e` the unit vector along `a ᵥ* L` (`unitCut`), the next ellipsoid is
--   the image of the unit ball under `v ↦ c + L (stepMap k α e v)`, that is
--   `ell (nextCenter k c L a) (nextMatrix k L a)`, with `α = k/√(k² - 1)` in dimension `k ≥ 2`.
--   * `cut_subset`: the part of `ell c L` kept by the cut lies in the next ellipsoid
--     (`halfBall_subset`).
--   * `volume_affine_image`: `v ↦ c + L v` multiplies Lebesgue measure by `|det L|`.
--   * `volume_next`: the next ellipsoid has measure at most `exp(-1/(2(k + 1)))` times the measure of
--     `ell c L` (`step_volume_ratio`).
--   * `volume_iterate`, `ofReal_exp_pow`: after `N` steps with ratio `r`, the measure is at most
--     `r^N` times the initial measure, and `exp(x)^N = exp(N x)`.
--   This file asserts nothing about rational arithmetic, rounding or machines.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidMethod.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
The central-cut ellipsoid step in general position, over the reals.

An ellipsoid is `ell c L = {c + L v : v ⬝ᵥ v ≤ 1}` for a centre `c` and a matrix `L`. A cut through
the centre is the half-space `{x : a ⬝ᵥ (x - c) ≤ 0}`. In the coordinates `v`, the cut is
`(a ᵥ* L) ⬝ᵥ v ≤ 0`; with `e` the unit vector along `a ᵥ* L` (`unitCut`), the next ellipsoid is
the image of the unit ball under `v ↦ c + L (stepMap k α e v)`, that is
`ell (nextCenter k c L a) (nextMatrix k L a)`, with `α = k/√(k² - 1)` in dimension `k ≥ 2`.

* `cut_subset`: the part of `ell c L` kept by the cut lies in the next ellipsoid
  (`halfBall_subset`).
* `volume_affine_image`: `v ↦ c + L v` multiplies Lebesgue measure by `|det L|`.
* `volume_next`: the next ellipsoid has measure at most `exp(-1/(2(k + 1)))` times the measure of
  `ell c L` (`step_volume_ratio`).
* `volume_iterate`, `ofReal_exp_pow`: after `N` steps with ratio `r`, the measure is at most
  `r^N` times the initial measure, and `exp(x)^N = exp(N x)`.

This file asserts nothing about rational arithmetic, rounding or machines.
-/
import Definitions.hex_a6.hex_93.Def_PNPMission_SDP_EllipsoidVolume

open Matrix MeasureTheory

namespace PNPMission.Ellipsoid

/-- The closed unit ball for the dot product. -/
noncomputable def unitBall (k : ℕ) : Set (Fin k → ℝ) := {v | v ⬝ᵥ v ≤ 1}

/-- The ellipsoid `c + L(unit ball)`. -/
noncomputable def ell {k : ℕ} (c : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ) :
    Set (Fin k → ℝ) :=
  (fun v => c + L *ᵥ v) '' unitBall k

/-- The unit vector along a nonzero vector `g`. -/
noncomputable def unitCut {k : ℕ} (g : Fin k → ℝ) : Fin k → ℝ :=
  (1 / Real.sqrt (g ⬝ᵥ g)) • g

/-- The centre of the next ellipsoid. -/
noncomputable def nextCenter (k : ℕ) (c a : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ) :
    Fin k → ℝ :=
  c + L *ᵥ (-((1 / ((k : ℝ) + 1)) • unitCut (a ᵥ* L)))

/-- The matrix of the next ellipsoid. -/
noncomputable def nextMatrix (k : ℕ) (a : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  L * stepMatrix (k : ℝ) ((k : ℝ) / Real.sqrt ((k : ℝ) ^ 2 - 1)) (unitCut (a ᵥ* L))

theorem unitCut_norm {k : ℕ} (g : Fin k → ℝ) (hg : g ≠ 0) :
    unitCut g ⬝ᵥ unitCut g = 1 := by
  have hpos : 0 < g ⬝ᵥ g :=
    lt_of_le_of_ne (self_dot_nonneg g) (fun h => hg (dotProduct_self_eq_zero.mp h.symm))
  have hs := Real.sq_sqrt hpos.le
  unfold unitCut
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc 1 / Real.sqrt (g ⬝ᵥ g) * (1 / Real.sqrt (g ⬝ᵥ g) * (g ⬝ᵥ g))
      = (g ⬝ᵥ g) / Real.sqrt (g ⬝ᵥ g) ^ 2 := by ring
    _ = 1 := by rw [hs, div_self hpos.ne']

theorem unitCut_nonpos {k : ℕ} (g u : Fin k → ℝ) (h : g ⬝ᵥ u ≤ 0) :
    unitCut g ⬝ᵥ u ≤ 0 := by
  unfold unitCut
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

theorem stepMap_apply {k : ℕ} (d α : ℝ) (e v : Fin k → ℝ) :
    stepMap d α e v = stepMatrix d α e *ᵥ v + -((1 / (d + 1)) • e) := by
  rw [stepMap_eq, Function.comp_apply, Matrix.toLin'_apply]

theorem next_apply (k : ℕ) (c a : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    nextCenter k c a L + nextMatrix k a L *ᵥ v =
      c + L *ᵥ stepMap (k : ℝ) ((k : ℝ) / Real.sqrt ((k : ℝ) ^ 2 - 1)) (unitCut (a ᵥ* L)) v := by
  unfold nextCenter nextMatrix
  rw [stepMap_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

/-- The part of `ell c L` kept by a central cut lies in the next ellipsoid. -/
theorem cut_subset {k : ℕ} (hk : 2 ≤ k) (c a : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ)
    (hg : a ᵥ* L ≠ 0) :
    ell c L ∩ {x | a ⬝ᵥ (x - c) ≤ 0} ⊆ ell (nextCenter k c a L) (nextMatrix k a L) := by
  unfold ell
  rintro x ⟨⟨u, hu, rfl⟩, hcut⟩
  simp only [Set.mem_ofPred_eq] at hcut
  rw [add_sub_cancel_left, Matrix.dotProduct_mulVec] at hcut
  have hd : (1 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨hα, hαd⟩ := alpha_spec (k : ℝ) hd
  have he := unitCut_norm (a ᵥ* L) hg
  have hcut' := unitCut_nonpos (a ᵥ* L) u hcut
  obtain ⟨v, hv, hvu⟩ := halfBall_subset (k : ℝ) ((k : ℝ) / Real.sqrt ((k : ℝ) ^ 2 - 1)) hd hα
    hαd (unitCut (a ᵥ* L)) u he hu hcut'
  refine ⟨v, hv, ?_⟩
  show nextCenter k c a L + nextMatrix k a L *ᵥ v = c + L *ᵥ u
  rw [next_apply, hvu]

/-- `v ↦ c + L v` multiplies Lebesgue measure by `|det L|`. -/
theorem volume_affine_image {k : ℕ} (c : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ)
    (s : Set (Fin k → ℝ)) :
    volume ((fun v => c + L *ᵥ v) '' s) = ENNReal.ofReal |L.det| * volume s := by
  have hf : (fun v => c + L *ᵥ v) = (fun x => x + c) ∘ (Matrix.toLin' L) := by
    funext v
    rw [Function.comp_apply, Matrix.toLin'_apply, add_comm]
  rw [hf, Set.image_comp, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, LinearMap.det_toLin']

theorem volume_ell {k : ℕ} (c : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ) :
    volume (ell c L) = ENNReal.ofReal |L.det| * volume (unitBall k) :=
  volume_affine_image c L (unitBall k)

/-- One central-cut step multiplies the measure of the ellipsoid by at most
`exp(-1/(2(k + 1)))`. -/
theorem volume_next {k : ℕ} (hk : 2 ≤ k) (c a : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ)
    (hg : a ᵥ* L ≠ 0) :
    volume (ell (nextCenter k c a L) (nextMatrix k a L)) ≤
      ENNReal.ofReal (Real.exp (-1 / (2 * ((k : ℝ) + 1)))) * volume (ell c L) := by
  have hfun : (fun v => nextCenter k c a L + nextMatrix k a L *ᵥ v) =
      (fun w => c + L *ᵥ w) ∘
        stepMap (k : ℝ) ((k : ℝ) / Real.sqrt ((k : ℝ) ^ 2 - 1)) (unitCut (a ᵥ* L)) := by
    funext v
    rw [Function.comp_apply, next_apply]
  have h := step_volume_ratio k hk (unitCut (a ᵥ* L)) (unitCut_norm (a ᵥ* L) hg) (unitBall k)
  unfold ell
  rw [hfun, Set.image_comp, volume_affine_image, volume_affine_image]
  calc ENNReal.ofReal |L.det| *
        volume (stepMap (k : ℝ) ((k : ℝ) / Real.sqrt ((k : ℝ) ^ 2 - 1)) (unitCut (a ᵥ* L)) ''
          unitBall k)
      ≤ ENNReal.ofReal |L.det| *
          (ENNReal.ofReal (Real.exp (-1 / (2 * ((k : ℝ) + 1)))) * volume (unitBall k)) :=
        mul_le_mul_of_nonneg_left h zero_le
    _ = ENNReal.ofReal (Real.exp (-1 / (2 * ((k : ℝ) + 1)))) *
          (ENNReal.ofReal |L.det| * volume (unitBall k)) := by ring

/-- `N` steps with ratio `r` multiply the measure by at most `r ^ N`. -/
theorem volume_iterate (r : ENNReal) (w : ℕ → ENNReal) (h : ∀ n, w (n + 1) ≤ r * w n) :
    ∀ N : ℕ, w N ≤ r ^ N * w 0 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    calc w (N + 1) ≤ r * w N := h N
      _ ≤ r * (r ^ N * w 0) := mul_le_mul_of_nonneg_left ih zero_le
      _ = r ^ (N + 1) * w 0 := by ring

theorem ofReal_exp_pow (x : ℝ) (N : ℕ) :
    ENNReal.ofReal (Real.exp x) ^ N = ENNReal.ofReal (Real.exp (N * x)) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos x).le, ← Real.exp_nat_mul]

end PNPMission.Ellipsoid


