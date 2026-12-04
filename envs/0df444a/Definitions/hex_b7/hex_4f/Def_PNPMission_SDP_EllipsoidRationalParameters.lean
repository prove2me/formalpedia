-- Prove2me | Definitions.hex_b7.hex_4f.Def_PNPMission_SDP_EllipsoidRationalParameters
-- name    : PNPMission_SDP_EllipsoidRationalParameters
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:15:07.708171+00:00
-- url     : https://prove2.me/theorems/b74f002c-0013-594b-97ec-ecf04ce5c663
-- title:
--   SDP solver work: Ellipsoid Rational Parameters
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidRationalParameters.lean`).
--
--   Concrete, computable rational parameters for the inexact ellipsoid step.
--   The normalization error is proved from an integer square-root calculation.
--   These results remove the existential parameter choices in EllipsoidInexact;
--   they do not assert a polynomial-time machine or bounded matrix-entry growth.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidRationalParameters.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Concrete, computable rational parameters for the inexact ellipsoid step.
The normalization error is proved from an integer square-root calculation.
These results remove the existential parameter choices in EllipsoidInexact;
they do not assert a polynomial-time machine or bounded matrix-entry growth.
-/
import Definitions.hex_45.hex_32.Def_PNPMission_SDP_RationalSqrt
import Definitions.hex_01.hex_0b.Def_PNPMission_SDP_EllipsoidInexact

open Matrix
open PNPMission.RationalSqrt

namespace PNPMission.Ellipsoid

/-- The per-dimension error allowance. -/
def rationalMu (k : ℕ) : ℚ := 1 / (8 * (k : ℚ) ^ 2)

def rationalAlpha (k : ℕ) : ℚ :=
  relativeUpperSqrt ((k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1)) (rationalMu k / 16)

def rationalGamma (k : ℕ) : ℚ := 1 + rationalMu k / 4

/-- A rational upper approximation to a nonzero cut-vector norm. -/
def normUpper {k : ℕ} (g : Fin k → ℚ) : ℚ :=
  relativeUpperSqrt (g ⬝ᵥ g) (rationalMu k / 16)

theorem rationalMu_spec (k : ℕ) (hk : 2 ≤ k) :
    0 < (rationalMu k : ℝ) ∧ (rationalMu k : ℝ) ≤ 1 ∧
      (rationalMu k : ℝ) * (8 * (k : ℝ) ^ 2) ≤ 1 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (rationalMu k : ℝ) = 1 / (8 * (k : ℝ) ^ 2) := by
    simp [rationalMu]
  rw [he]
  have hd : (0 : ℝ) < 8 * (k : ℝ) ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · apply (div_le_one hd).mpr
    nlinarith
  · rw [div_mul_cancel₀ _ hd.ne']

/-- Both the containment lower bound and volume upper bound on α hold for
an actual rational number computed by `Nat.sqrt`. -/
theorem rationalAlpha_spec (k : ℕ) (hk : 2 ≤ k) :
    0 < (rationalAlpha k : ℝ) ∧
      (k : ℝ) ^ 2 ≤ (rationalAlpha k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) ∧
      (rationalAlpha k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) ≤
        (k : ℝ) ^ 2 * (1 + (rationalMu k : ℝ)) := by
  obtain ⟨hmu, hmu1, -⟩ := rationalMu_spec k hk
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkQ : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have hA : (0 : ℚ) < (k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1) :=
    div_pos (by positivity) (by nlinarith)
  have hmQ : (0 : ℚ) < rationalMu k / 16 := by
    have : (0 : ℚ) < rationalMu k := by exact_mod_cast hmu
    positivity
  obtain ⟨hlo, hhi⟩ := relativeUpperSqrt_spec _ _ hA hmQ
  have hcast : (((k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1) : ℚ) : ℝ) =
      (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by push_cast; rfl
  have heps : ((rationalMu k / 16 : ℚ) : ℝ) = (rationalMu k : ℝ) / 16 := by push_cast; rfl
  change Real.sqrt _ < (rationalAlpha k : ℝ) at hlo
  change (rationalAlpha k : ℝ) ≤ (1 + _) * Real.sqrt _ at hhi
  rw [hcast] at hlo
  rw [hcast, heps] at hhi
  let s := Real.sqrt ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1))
  have hx : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
  have hspos : 0 < s := Real.sqrt_pos.mpr (div_pos (by positivity) hx)
  have hs : s ^ 2 * ((k : ℝ) ^ 2 - 1) = (k : ℝ) ^ 2 := by
    dsimp [s]
    rw [Real.sq_sqrt (div_nonneg (sq_nonneg _) hx.le), div_mul_cancel₀ _ hx.ne']
  have ha : 0 < (rationalAlpha k : ℝ) := hspos.trans hlo
  refine ⟨ha, ?_, ?_⟩
  · have hsq : s ^ 2 ≤ (rationalAlpha k : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq hx.le]
  · have he : (1 + (rationalMu k : ℝ) / 16) ^ 2 ≤ 1 + (rationalMu k : ℝ) := by
      nlinarith [mul_nonneg hmu.le (by linarith : (0 : ℝ) ≤ 1 - (rationalMu k : ℝ))]
    have hsq : (rationalAlpha k : ℝ) ^ 2 ≤ ((1 + (rationalMu k : ℝ) / 16) * s) ^ 2 := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq hx.le
    have hmul2 := mul_le_mul_of_nonneg_right he (sq_nonneg (k : ℝ))
    have heq : ((1 + (rationalMu k : ℝ) / 16) * s) ^ 2 * ((k : ℝ) ^ 2 - 1) =
        (1 + (rationalMu k : ℝ) / 16) ^ 2 * (k : ℝ) ^ 2 := by
      rw [mul_pow, mul_assoc, hs]
    rw [heq] at hmul
    nlinarith

/-- γ simultaneously absorbs a normalization error μ/16 and meets the
volume budget. -/
theorem rationalGamma_spec (k : ℕ) (hk : 2 ≤ k) (theta : ℝ)
    (ht : 1 - (rationalMu k : ℝ) / 16 ≤ theta) :
    0 < (rationalGamma k : ℝ) ∧
      (rationalGamma k : ℝ) ^ 2 ≤ 1 + (rationalMu k : ℝ) ∧
      (k : ℝ) ^ 2 + 2 * ((k : ℝ) + 1) * (1 - theta) ≤
        (rationalGamma k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
  obtain ⟨hm, hm1, -⟩ := rationalMu_spec k hk
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (rationalGamma k : ℝ) = 1 + (rationalMu k : ℝ) / 4 := by
    simp [rationalGamma]
  rw [he]
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith [mul_nonneg hm.le (by linarith : (0 : ℝ) ≤ 1 - (rationalMu k : ℝ))]
  · have ht' := mul_le_mul_of_nonneg_left (by linarith : 1 - theta ≤ (rationalMu k : ℝ) / 16)
        (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))
    have hk' : 2 * ((k : ℝ) + 1) / 16 ≤ (k : ℝ) ^ 2 / 2 := by nlinarith
    have hm' := mul_le_mul_of_nonneg_right hk' hm.le
    nlinarith [sq_nonneg ((rationalMu k : ℝ) * (k : ℝ))]

/-- The normalizing scalar computed over ℚ gives 0 < θ ≤ 1 and θ ≥ 1-μ/16. -/
theorem normUpper_spec {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0) :
    0 < (normUpper g : ℝ) ∧
      0 < Real.sqrt ((g ⬝ᵥ g : ℚ) : ℝ) / (normUpper g : ℝ) ∧
      Real.sqrt ((g ⬝ᵥ g : ℚ) : ℝ) / (normUpper g : ℝ) ≤ 1 ∧
      1 - (rationalMu k : ℝ) / 16 ≤
        Real.sqrt ((g ⬝ᵥ g : ℚ) : ℝ) / (normUpper g : ℝ) := by
  obtain ⟨hm, hm1, -⟩ := rationalMu_spec k hk
  have hgg : (0 : ℚ) < g ⬝ᵥ g :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (g i)))
      (fun h => hg (dotProduct_self_eq_zero.mp h.symm))
  have heps : (0 : ℚ) < rationalMu k / 16 := by
    have : (0 : ℚ) < rationalMu k := by exact_mod_cast hm
    positivity
  obtain ⟨hlo, hhi⟩ := relativeUpperSqrt_spec _ _ hgg heps
  change Real.sqrt _ < (normUpper g : ℝ) at hlo
  change (normUpper g : ℝ) ≤ (1 + _) * Real.sqrt _ at hhi
  have he : ((rationalMu k / 16 : ℚ) : ℝ) = (rationalMu k : ℝ) / 16 := by push_cast; rfl
  rw [he] at hhi
  have hs : 0 < Real.sqrt ((g ⬝ᵥ g : ℚ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hgg)
  have hn := hs.trans hlo
  refine ⟨hn, div_pos hs hn, (div_le_one hn).mpr hlo.le, ?_⟩
  apply (le_div_iff₀ hn).mpr
  have hfac : 0 ≤ 1 - (rationalMu k : ℝ) / 16 := by linarith
  have h := mul_le_mul_of_nonneg_left hhi hfac
  nlinarith [mul_nonneg (sq_nonneg (rationalMu k : ℝ)) hs.le]

end PNPMission.Ellipsoid


