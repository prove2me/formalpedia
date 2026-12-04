-- Prove2me | Definitions.hex_6c.hex_79.Def_PNPMission_SDP_RationalEllipsoidIteration
-- name    : PNPMission_SDP_RationalEllipsoidIteration
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:20:04.290465+00:00
-- url     : https://prove2.me/theorems/6c79cf8f-8eb3-58a5-ba19-538339a2a74a
-- title:
--   SDP solver work: Rational Ellipsoid Iteration
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/RationalEllipsoidIteration.lean`).
--
--   The computable rational central-cut transition in arbitrary position.
--   Containment and volume decay are proved for the transition actually defined
--   over ℚ. No real arithmetic is evaluated by the transition.
--   This is not yet a proof of bounded entry growth or a polynomial TM2 solver.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/RationalEllipsoidIteration.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
The computable rational central-cut transition in arbitrary position.
Containment and volume decay are proved for the transition actually defined
over ℚ. No real arithmetic is evaluated by the transition.
This is not yet a proof of bounded entry growth or a polynomial TM2 solver.
-/
import Definitions.hex_21.hex_5c.Def_PNPMission_SDP_RationalEllipsoidStep

open Matrix MeasureTheory

namespace PNPMission.Ellipsoid

def castVector {k : ℕ} (x : Fin k → ℚ) : Fin k → ℝ := fun i => (x i : ℝ)
def castMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) : Matrix (Fin k) (Fin k) ℝ :=
  A.map (fun q : ℚ => (q : ℝ))

@[simp] theorem castVector_add {k : ℕ} (x y : Fin k → ℚ) :
    castVector (x+y) = castVector x + castVector y := by ext i; simp [castVector]

@[simp] theorem castVector_mulVec {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) (x : Fin k → ℚ) :
    castVector (A *ᵥ x) = castMatrix A *ᵥ castVector x := by
  ext i
  simp [castVector, castMatrix, Matrix.mulVec, dotProduct]

@[simp] theorem castVector_vecMul {k : ℕ} (x : Fin k → ℚ) (A : Matrix (Fin k) (Fin k) ℚ) :
    castVector (x ᵥ* A) = castVector x ᵥ* castMatrix A := by
  ext i
  simp [castVector, castMatrix, Matrix.vecMul, dotProduct]

@[simp] theorem castMatrix_mul {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℚ) :
    castMatrix (A*B) = castMatrix A * castMatrix B := by
  ext i j
  simp [castMatrix, Matrix.mul_apply]

/-- The rational centre after the central cut with normal `a`. -/
def rationalNextCenter {k : ℕ} (c a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) : Fin k → ℚ :=
  c + L *ᵥ rationalStepShift (a ᵥ* L)

/-- The rational linear factor after the same cut. -/
def rationalNextMatrix {k : ℕ} (a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) :
    Matrix (Fin k) (Fin k) ℚ := L * rationalStepMatrix (a ᵥ* L)

/-- The exact transition identity, with no assumed implementation function. -/
theorem rationalNext_apply {k : ℕ} (c a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ)
    (v : Fin k → ℝ) :
    castVector (rationalNextCenter c a L) + castMatrix (rationalNextMatrix a L) *ᵥ v =
      castVector c + castMatrix L *ᵥ
        (castMatrix (rationalStepMatrix (a ᵥ* L)) *ᵥ v + castVector (rationalStepShift (a ᵥ* L))) := by
  simp only [rationalNextCenter, rationalNextMatrix, castVector_add, castVector_mulVec,
    castMatrix_mul, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  abel

/-- The actual rational transition keeps the cut half of the current ellipsoid. -/
theorem rationalNext_contains {k : ℕ} (hk : 2 ≤ k) (c a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (hg : a ᵥ* L ≠ 0) :
    ell (castVector c) (castMatrix L) ∩
        {x | castVector a ⬝ᵥ (x - castVector c) ≤ 0} ⊆
      ell (castVector (rationalNextCenter c a L)) (castMatrix (rationalNextMatrix a L)) := by
  rintro x ⟨⟨u, hu, rfl⟩, hcut⟩
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left, Matrix.dotProduct_mulVec] at hcut
  rw [← castVector_vecMul] at hcut
  obtain ⟨v, hv, heq⟩ := rationalStep_contains hk (a ᵥ* L) hg u hu hcut
  refine ⟨v, hv, ?_⟩
  change castVector (rationalNextCenter c a L) + castMatrix (rationalNextMatrix a L) *ᵥ v =
    castVector c + castMatrix L *ᵥ u
  rw [rationalNext_apply]
  change castVector c + castMatrix L *ᵥ
      ((rationalStepMatrix (a ᵥ* L)).map (fun q : ℚ => (q : ℝ)) *ᵥ v +
        (fun i => (rationalStepShift (a ᵥ* L) i : ℝ))) = _
  rw [heq]

/-- Nonsingularity is preserved by the implemented rational transition. -/
theorem rationalNext_det_ne_zero {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (hg : a ᵥ* L ≠ 0) (hL : (castMatrix L).det ≠ 0) :
    (castMatrix (rationalNextMatrix a L)).det ≠ 0 := by
  rw [rationalNextMatrix, castMatrix_mul, Matrix.det_mul]
  exact mul_ne_zero hL (rationalStep_det_pos hk (a ᵥ* L) hg).ne'

/-- The rational transition decreases volume by exp(-1/(4(k+1))). -/
theorem rationalNext_volume {k : ℕ} (hk : 2 ≤ k) (c a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (hg : a ᵥ* L ≠ 0) :
    volume (ell (castVector (rationalNextCenter c a L)) (castMatrix (rationalNextMatrix a L))) ≤
      ENNReal.ofReal (Real.exp (-1 / (4 * ((k : ℝ) + 1)))) *
        volume (ell (castVector c) (castMatrix L)) := by
  rw [volume_ell, volume_ell, rationalNextMatrix, castMatrix_mul, Matrix.det_mul, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg _)]
  have hp := rationalStep_det_pos hk (a ᵥ* L) hg
  have hle := rationalStep_volume_factor hk (a ᵥ* L) hg
  change _ * ENNReal.ofReal |((rationalStepMatrix (a ᵥ* L)).map (fun q : ℚ => (q : ℝ))).det| * _ ≤ _
  rw [abs_of_pos hp]
  calc _ ≤ ENNReal.ofReal |(castMatrix L).det| *
          ENNReal.ofReal (Real.exp (-1 / (4 * ((k : ℝ) + 1)))) * volume (unitBall k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hle) zero_le) zero_le
    _ = _ := by ring

end PNPMission.Ellipsoid


