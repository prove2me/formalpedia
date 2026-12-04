-- Prove2me | Definitions.hex_45.hex_32.Def_PNPMission_SDP_RationalSqrt
-- name    : PNPMission_SDP_RationalSqrt
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:00:59.47588+00:00
-- url     : https://prove2.me/theorems/4532ebdc-fb6f-50cb-8618-2c64927893fe
-- title:
--   SDP solver work: Rational Sqrt
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/RationalSqrt.lean`).
--
--   Executable rational upper square roots from integer square roots.
--   No real square root is evaluated by the algorithm. `upperSqrt q scale` uses
--   one `Nat.sqrt` on an integer and rational arithmetic. `relativeUpperSqrt`
--   chooses its scale explicitly from the positive rational error tolerance.
--   The real square roots occur only in correctness statements.
--   This file does not assert a TM2 time bound.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/RationalSqrt.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Executable rational upper square roots from integer square roots.

No real square root is evaluated by the algorithm. `upperSqrt q scale` uses
one `Nat.sqrt` on an integer and rational arithmetic. `relativeUpperSqrt`
chooses its scale explicitly from the positive rational error tolerance.
The real square roots occur only in correctness statements.

This file does not assert a TM2 time bound.
-/
import Mathlib

namespace PNPMission.RationalSqrt

/-- Positive integer scale for a relative upper square-root approximation. -/
def precision (q eps : ℚ) : ℕ := Nat.ceil ((q + 1) / (eps * q)) + 1

/-- Integer-radical construction, defined also on negative inputs. Correctness
below is for nonnegative inputs and positive scales. -/
def upperSqrt (q : ℚ) (scale : ℕ) : ℚ :=
  ((Nat.sqrt (q.num.toNat * q.den * scale ^ 2) + 1 : ℕ) : ℚ) /
    ((q.den * scale : ℕ) : ℚ)

def relativeUpperSqrt (q eps : ℚ) : ℚ := upperSqrt q (precision q eps)

theorem precision_pos (q eps : ℚ) : 0 < precision q eps := by
  unfold precision
  omega

private theorem num_cast (q : ℚ) (hq : 0 ≤ q) : (q.num.toNat : ℚ) = q * q.den := by
  rw [Rat.mul_den_eq_num]
  exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)

/-- Certified additive bracket: sqrt(q) < output ≤ sqrt(q) + 1/(den(q)·scale). -/
theorem upperSqrt_spec (q : ℚ) (hq : 0 ≤ q) (scale : ℕ) (hs : 0 < scale) :
    Real.sqrt (q : ℝ) < (upperSqrt q scale : ℝ) ∧
      (upperSqrt q scale : ℝ) ≤ Real.sqrt (q : ℝ) + 1 / ((q.den : ℝ) * scale) := by
  let T := q.num.toNat * q.den * scale ^ 2
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hsR : (0 : ℝ) < scale := by exact_mod_cast hs
  have hD : (0 : ℝ) < (q.den : ℝ) * scale := mul_pos hd hsR
  have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hnum : (q.num.toNat : ℝ) = (q : ℝ) * q.den := by
    exact_mod_cast num_cast q hq
  have hT : (T : ℝ) = (q : ℝ) * ((q.den : ℝ) * scale) ^ 2 := by
    dsimp [T]
    push_cast
    rw [hnum]
    ring
  have hlo : (Nat.sqrt T : ℝ) ^ 2 ≤ (T : ℝ) := by exact_mod_cast Nat.sqrt_le' T
  have hhi : (T : ℝ) < ((Nat.sqrt T : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' T
  have hroot := Real.sq_sqrt hqR
  have hn : (0 : ℝ) ≤ Nat.sqrt T := Nat.cast_nonneg _
  have hr := Real.sqrt_nonneg (q : ℝ)
  have hrootD : (Real.sqrt (q : ℝ) * ((q.den : ℝ) * scale)) ^ 2 = (T : ℝ) := by
    rw [mul_pow, hroot, hT]
  have hL : (Nat.sqrt T : ℝ) ≤ Real.sqrt (q : ℝ) * ((q.den : ℝ) * scale) := by
    nlinarith [mul_nonneg hr hD.le]
  have hH : Real.sqrt (q : ℝ) * ((q.den : ℝ) * scale) < (Nat.sqrt T : ℝ) + 1 := by
    nlinarith [mul_nonneg hr hD.le]
  have he : (upperSqrt q scale : ℝ) = ((Nat.sqrt T : ℝ) + 1) / ((q.den : ℝ) * scale) := by
    simp [upperSqrt, T]
  rw [he]
  constructor
  · exact (lt_div_iff₀ hD).mpr hH
  · apply (div_le_iff₀ hD).mpr
    calc (Nat.sqrt T : ℝ) + 1 ≤ Real.sqrt (q : ℝ) * ((q.den : ℝ) * scale) + 1 :=
          by linarith
      _ = (Real.sqrt (q : ℝ) + 1 / ((q.den : ℝ) * scale)) * ((q.den : ℝ) * scale) := by
        field_simp

theorem precision_error (q eps : ℚ) (hq : 0 < q) (heps : 0 < eps) :
    1 / ((q.den : ℝ) * precision q eps) ≤ (eps : ℝ) * Real.sqrt (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have heR : (0 : ℝ) < eps := by exact_mod_cast heps
  have hs : (0 : ℝ) < precision q eps := by exact_mod_cast precision_pos q eps
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hc : (q + 1) / (eps * q) ≤ (precision q eps : ℚ) := by
    have h := (Nat.ceil_le (a := (q + 1) / (eps * q))).mp (le_refl (Nat.ceil _))
    dsimp [precision]
    push_cast
    linarith
  have hcR : ((q : ℝ) + 1) / ((eps : ℝ) * q) ≤ (precision q eps : ℝ) := by
    exact_mod_cast hc
  have hp : (0 : ℝ) < (eps : ℝ) * q := mul_pos heR hqR
  have hcM := (div_le_iff₀ hp).mp hcR
  have hroot := Real.sq_sqrt hqR.le
  have hr := Real.sqrt_nonneg (q : ℝ)
  have hl : (q : ℝ) / ((q : ℝ) + 1) ≤ Real.sqrt (q : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 1)).mpr
    nlinarith [sq_nonneg (Real.sqrt (q : ℝ) - 1), mul_nonneg hr hqR.le]
  have hscale : 1 / (precision q eps : ℝ) ≤ (eps : ℝ) * ((q : ℝ) / ((q : ℝ) + 1)) := by
    apply (div_le_iff₀ hs).mpr
    rw [show (eps : ℝ) * ((q : ℝ) / ((q : ℝ) + 1)) * (precision q eps : ℝ) =
      ((precision q eps : ℝ) * ((eps : ℝ) * q)) / ((q : ℝ) + 1) by ring]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 1)).mpr (by simpa using hcM)
  have hden : 1 / ((q.den : ℝ) * precision q eps) ≤ 1 / (precision q eps : ℝ) := by
    exact one_div_le_one_div_of_le hs (by nlinarith)
  exact hden.trans (hscale.trans (mul_le_mul_of_nonneg_left hl heR.le))

/-- Relative approximation by an executable rational function, with no real oracle. -/
theorem relativeUpperSqrt_spec (q eps : ℚ) (hq : 0 < q) (heps : 0 < eps) :
    Real.sqrt (q : ℝ) < (relativeUpperSqrt q eps : ℝ) ∧
      (relativeUpperSqrt q eps : ℝ) ≤ (1 + (eps : ℝ)) * Real.sqrt (q : ℝ) := by
  obtain ⟨hlo, hhi⟩ := upperSqrt_spec q hq.le (precision q eps) (precision_pos q eps)
  have herr := precision_error q eps hq heps
  exact ⟨hlo, by dsimp [relativeUpperSqrt]; linarith⟩

end PNPMission.RationalSqrt


