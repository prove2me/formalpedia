-- Prove2me | Definitions.hex_21.hex_5c.Def_PNPMission_SDP_RationalEllipsoidStep
-- name    : PNPMission_SDP_RationalEllipsoidStep
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:19:10.585158+00:00
-- url     : https://prove2.me/theorems/215c1673-dec9-5357-a986-98ea8632a591
-- title:
--   SDP solver work: Rational Ellipsoid Step
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/RationalEllipsoidStep.lean`).
--
--   A rational affine representation of an inexact central ellipsoid step.
--   The real unit normal is eliminated algebraically: its outer product is
--   `g gᵀ / (gᵀg)`, and its shifted centre uses the rational upper norm.
--   No real value is evaluated by `rationalStepMatrix` or `rationalStepShift`.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/RationalEllipsoidStep.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
A rational affine representation of an inexact central ellipsoid step.
The real unit normal is eliminated algebraically: its outer product is
`g gᵀ / (gᵀg)`, and its shifted centre uses the rational upper norm.
No real value is evaluated by `rationalStepMatrix` or `rationalStepShift`.
-/
import Definitions.hex_b7.hex_4f.Def_PNPMission_SDP_EllipsoidRationalParameters
import Definitions.hex_69.hex_2b.Def_PNPMission_SDP_EllipsoidMethod

open Matrix MeasureTheory

namespace PNPMission.Ellipsoid

/-- Rational linear factor in normalized ellipsoid coordinates. -/
def rationalStepMatrix {k : ℕ} (g : Fin k → ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  rationalGamma k • (rationalAlpha k • (1 : Matrix (Fin k) (Fin k) ℚ) +
    (((k : ℚ) / ((k : ℚ) + 1) - rationalAlpha k) / (g ⬝ᵥ g)) • vecMulVec g g)

/-- Rational shift in normalized ellipsoid coordinates. -/
def rationalStepShift {k : ℕ} (g : Fin k → ℚ) : Fin k → ℚ :=
  (-(1 / (((k : ℚ) + 1) * normUpper g))) • g

private theorem cast_dot_self {k : ℕ} (g : Fin k → ℚ) :
    (((g ⬝ᵥ g : ℚ) : ℝ)) = (fun i => (g i : ℝ)) ⬝ᵥ (fun i => (g i : ℝ)) := by
  simp [dotProduct]

/-- The rational matrix equals the real inexact linear factor. -/
theorem rationalStepMatrix_cast {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) :
    (rationalStepMatrix g).map (fun q : ℚ => (q : ℝ)) =
      (rationalGamma k : ℝ) • stepMatrix (k : ℝ) (rationalAlpha k : ℝ)
        (unitCut (fun i => (g i : ℝ))) := by
  have hG : (0 : ℚ) < g ⬝ᵥ g :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (g i)))
      (fun h => hg (dotProduct_self_eq_zero.mp h.symm))
  have hGr : (0 : ℝ) < ((g ⬝ᵥ g : ℚ) : ℝ) := by exact_mod_cast hG
  have hs := Real.sq_sqrt hGr.le
  have hroot : Real.sqrt (((g ⬝ᵥ g : ℚ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hGr).ne'
  ext i j
  simp only [rationalStepMatrix, stepMatrix, Matrix.map_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, unitCut,
    Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
    Matrix.one_apply, apply_ite, Rat.cast_one, Rat.cast_zero]
  rw [← cast_dot_self]
  have hinv : (1 / Real.sqrt (((g ⬝ᵥ g : ℚ) : ℝ))) *
      (1 / Real.sqrt (((g ⬝ᵥ g : ℚ) : ℝ))) = 1 / (((g ⬝ᵥ g : ℚ) : ℝ)) := by
        rw [one_div_mul_one_div, ← pow_two, hs]
  linear_combination (-(rationalGamma k : ℝ) *
    ((k : ℝ) / ((k : ℝ) + 1) - (rationalAlpha k : ℝ)) * (g i : ℝ) * (g j : ℝ)) * hinv

/-- The rational shift equals the real centre displacement with θ = sqrt(gᵀg)/q. -/
theorem rationalStepShift_cast {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) :
    (fun i => (rationalStepShift g i : ℝ)) =
      -((Real.sqrt (((g ⬝ᵥ g : ℚ) : ℝ)) / (normUpper g : ℝ) /
          ((k : ℝ) + 1)) • unitCut (fun i => (g i : ℝ))) := by
  have hG : (0 : ℚ) < g ⬝ᵥ g :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (g i)))
      (fun h => hg (dotProduct_self_eq_zero.mp h.symm))
  have hs : Real.sqrt (((g ⬝ᵥ g : ℚ) : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast hG)).ne'
  ext i
  simp only [rationalStepShift, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, unitCut,
    Rat.cast_mul, Rat.cast_neg, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  rw [← cast_dot_self]
  field_simp

/-- The rational affine step is exactly the inexact step with the computed parameters. -/
theorem rationalStep_apply {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) (v : Fin k → ℝ) :
    (rationalStepMatrix g).map (fun q : ℚ => (q : ℝ)) *ᵥ v +
        (fun i => (rationalStepShift g i : ℝ)) =
      stepMapI (k : ℝ) (rationalAlpha k : ℝ) (rationalGamma k : ℝ)
        (Real.sqrt (((g ⬝ᵥ g : ℚ) : ℝ)) / (normUpper g : ℝ))
        (unitCut (fun i => (g i : ℝ))) v := by
  rw [rationalStepMatrix_cast g hg, rationalStepShift_cast g hg, Matrix.smul_mulVec,
    stepMatrix_mulVec]
  rfl

/-- A fully specified rational affine map contains the half unit ball. -/
theorem rationalStep_contains {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0)
    (u : Fin k → ℝ) (hu : u ⬝ᵥ u ≤ 1) (hcut : (fun i => (g i : ℝ)) ⬝ᵥ u ≤ 0) :
    ∃ v : Fin k → ℝ, v ⬝ᵥ v ≤ 1 ∧
      (rationalStepMatrix g).map (fun q : ℚ => (q : ℝ)) *ᵥ v +
        (fun i => (rationalStepShift g i : ℝ)) = u := by
  obtain ⟨ha, hal, -⟩ := rationalAlpha_spec k hk
  obtain ⟨-, ht0, ht1, htlow⟩ := normUpper_spec hk g hg
  obtain ⟨hgam, -, hbudget⟩ := rationalGamma_spec k hk _ htlow
  have hcast : (fun i => (g i : ℝ)) ≠ 0 := by
    intro h
    apply hg
    funext i
    have hi : (g i : ℝ) = 0 := congrFun h i
    have hiQ : g i = 0 := by exact_mod_cast hi
    exact hiQ
  have hd : (1 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨v, hv, heq⟩ := halfBall_subset_inexact (k : ℝ) _ _ _ hd ha hal ht0.le ht1 hgam hbudget
    (unitCut (fun i => (g i : ℝ))) u (unitCut_norm _ hcast) hu (unitCut_nonpos _ u hcut)
  exact ⟨v, hv, by rw [rationalStep_apply g hg]; exact heq⟩


/-- Determinant of the rational step, evaluated after coercion to the reals. -/
theorem rationalStep_det {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0) :
    ((rationalStepMatrix g).map (fun q : ℚ => (q : ℝ))).det =
      (rationalGamma k : ℝ) ^ k *
        ((rationalAlpha k : ℝ) ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1))) := by
  have hcast : (fun i => (g i : ℝ)) ≠ 0 := by
    intro h
    apply hg
    funext i
    have hi : (g i : ℝ) = 0 := congrFun h i
    have hiQ : g i = 0 := by exact_mod_cast hi
    exact hiQ
  rw [rationalStepMatrix_cast g hg, Matrix.det_smul, Fintype.card_fin,
    det_stepMatrix (by omega) (k : ℝ) (rationalAlpha k : ℝ)
      (rationalAlpha_spec k hk).1.ne' _ (unitCut_norm _ hcast)]

/-- The implemented rational affine factor is nonsingular. -/
theorem rationalStep_det_pos {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0) :
    0 < ((rationalStepMatrix g).map (fun q : ℚ => (q : ℝ))).det := by
  rw [rationalStep_det hk g hg]
  have ha := (rationalAlpha_spec k hk).1
  have hm := (rationalMu_spec k hk).1
  have hgam : 0 < (rationalGamma k : ℝ) := by simp [rationalGamma]; positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  positivity

/-- A rational step retains a strict, explicit volume decrease. -/
theorem rationalStep_volume_factor {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0) :
    ((rationalStepMatrix g).map (fun q : ℚ => (q : ℝ))).det ≤
      Real.exp (-1 / (4 * ((k : ℝ) + 1))) := by
  obtain ⟨hm, -, hmb⟩ := rationalMu_spec k hk
  obtain ⟨-, -, hau⟩ := rationalAlpha_spec k hk
  obtain ⟨-, -, -, ht⟩ := normUpper_spec hk g hg
  obtain ⟨-, hgu, -⟩ := rationalGamma_spec k hk _ ht
  have hsq := volume_factor_inexact k hk (rationalAlpha k : ℝ) (rationalGamma k : ℝ)
    (rationalMu k : ℝ) hm.le hmb hau hgu
  rw [← rationalStep_det hk g hg] at hsq
  have heq : Real.exp (-1 / (4 * ((k : ℝ) + 1))) ^ 2 =
      Real.exp (-1 / (2 * ((k : ℝ) + 1))) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [← heq] at hsq
  nlinarith [rationalStep_det_pos hk g hg, Real.exp_pos (-1 / (4 * ((k : ℝ) + 1)))]

/-- Measure bound for the actual rational affine map, including its shift. -/
theorem rationalStep_volume {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0)
    (S : Set (Fin k → ℝ)) :
    volume ((fun v => (rationalStepMatrix g).map (fun q : ℚ => (q : ℝ)) *ᵥ v +
        (fun i => (rationalStepShift g i : ℝ))) '' S) ≤
      ENNReal.ofReal (Real.exp (-1 / (4 * ((k : ℝ) + 1)))) * volume S := by
  have hf : (fun v => (rationalStepMatrix g).map (fun q : ℚ => (q : ℝ)) *ᵥ v +
        (fun i => (rationalStepShift g i : ℝ))) =
      (fun v => (fun i => (rationalStepShift g i : ℝ)) +
        (rationalStepMatrix g).map (fun q : ℚ => (q : ℝ)) *ᵥ v) := by
    funext v
    exact add_comm _ _
  rw [hf, volume_affine_image, abs_of_pos (rationalStep_det_pos hk g hg)]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (rationalStep_volume_factor hk g hg)) zero_le

end PNPMission.Ellipsoid


