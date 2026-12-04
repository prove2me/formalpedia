-- Prove2me | Definitions.hex_77.hex_a4.Def_PNPMission_SDP_ZwickCore
-- name    : PNPMission_SDP_ZwickCore
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:00:55.867278+00:00
-- url     : https://prove2.me/theorems/77a4256b-3120-5f5a-b07e-4b7fa2d6ed2d
-- title:
--   SDP solver work: Zwick Core
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/ZwickCore.lean`).
--
--   Checked components of a Zwick alternative. This file deliberately asserts no
--   SDP-solver, analytic rounding, or polynomial-time-machine existence theorem.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/ZwickCore.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Checked components of a Zwick alternative. This file deliberately asserts no
SDP-solver, analytic rounding, or polynomial-time-machine existence theorem.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

noncomputable section

namespace PNPMission.Zwick

/-- One orthogonal noise coordinate per variable, shared by its occurrences. -/
def noiseKernel {N : ℕ} (name : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 : Matrix ℕ ℕ ℝ).submatrix name name

@[simp] theorem noiseKernel_apply {N : ℕ} (name : Fin N → ℕ) (p q : Fin N) :
    noiseKernel name p q = if name p = name q then 1 else 0 := by
  simp [noiseKernel, Matrix.one_apply]

theorem noiseKernel_psd {N : ℕ} (name : Fin N → ℕ) :
    (noiseKernel name).PosSemidef :=
  (Matrix.PosSemidef.one : (1 : Matrix ℕ ℕ ℝ).PosSemidef).submatrix name

/-- Covariance after outward rotation; c is the squared cosine of the angle. -/
def rotate {N : ℕ} (c : ℝ) (name : Fin N → ℕ)
    (X : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  c • X + (1 - c) • noiseKernel name

theorem rotate_psd {N : ℕ} (c : ℝ) (name : Fin N → ℕ)
    (X : Matrix (Fin N) (Fin N) ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hX : X.PosSemidef) : (rotate c name X).PosSemidef := by
  exact (hX.smul hc).add ((noiseKernel_psd name).smul (sub_nonneg.mpr hc1))

theorem rotate_diag {N : ℕ} (c : ℝ) (name : Fin N → ℕ)
    (X : Matrix (Fin N) (Fin N) ℝ) (hX : ∀ p, X p p = 1) (p : Fin N) :
    rotate c name X p p = 1 := by
  simp [rotate, hX]

theorem rotate_same {N : ℕ} (c : ℝ) (name : Fin N → ℕ)
    (X : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N)
    (hn : name p = name q) (hX : X p q = 1) : rotate c name X p q = 1 := by
  simp [rotate, hn, hX]

theorem rotate_different {N : ℕ} (c : ℝ) (name : Fin N → ℕ)
    (X : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N)
    (hn : name p ≠ name q) : rotate c name X p q = c * X p q := by
  simp [rotate, hn]

/-- Executable rational version of the shared-noise rotation. -/
def rotateRat {N : ℕ} (c : ℚ) (name : Fin N → ℕ)
    (X : Matrix (Fin N) (Fin N) ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  fun p q => c * X p q + (1 - c) * (if name p = name q then 1 else 0)

theorem rotateRat_cast {N : ℕ} (c : ℚ) (name : Fin N → ℕ)
    (X : Matrix (Fin N) (Fin N) ℚ) :
    (rotateRat c name X).map (fun q : ℚ => (q : ℝ)) =
      rotate (c : ℝ) name (X.map (fun q : ℚ => (q : ℝ))) := by
  ext p q
  by_cases h : name p = name q <;> simp [rotateRat, rotate, h]

theorem rotateRat_psd {N : ℕ} (c : ℚ) (name : Fin N → ℕ)
    (X : Matrix (Fin N) (Fin N) ℚ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hX : (X.map (fun q : ℚ => (q : ℝ))).PosSemidef) :
    ((rotateRat c name X).map (fun q : ℚ => (q : ℝ))).PosSemidef := by
  rw [rotateRat_cast]
  exact rotate_psd (c : ℝ) name _ (by exact_mod_cast hc) (by exact_mod_cast hc1) hX

/-- Independent occurrence noise fails to preserve a repeated variable. -/
theorem independent_occurrence_noise_fails {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N) (hpq : p ≠ q)
    (hX : X p q = 1) :
    ((979 / 1000 : ℝ) • X + (1 - 979 / 1000 : ℝ) •
      (1 : Matrix (Fin N) (Fin N) ℝ)) p q ≠ 1 := by
  norm_num [Matrix.one_apply, hpq, hX]

/-- Local correlation constraints of the mission's basic relaxation. -/
def Local (a b d : ℝ) : Prop :=
  -1 ≤ a + b + d ∧ -1 ≤ a - b - d ∧
  -1 ≤ -a + b - d ∧ -1 ≤ -a - b + d

private theorem scaled_lower (c x : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : -1 ≤ x) : -1 ≤ c * x := by
  have h := mul_le_mul_of_nonneg_left hx hc
  nlinarith

theorem local_scaled (c a b d : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (h : Local a b d) : Local (c * a) (c * b) (c * d) := by
  rcases h with ⟨h0, h1, h2, h3⟩
  dsimp [Local]
  have h0' := scaled_lower c (a + b + d) hc hc1 h0
  have h1' := scaled_lower c (a - b - d) hc hc1 h1
  have h2' := scaled_lower c (-a + b - d) hc hc1 h2
  have h3' := scaled_lower c (-a - b + d) hc hc1 h3
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

def score (a b d : ℝ) : ℝ := (3 - a - b - d) / 4

/-- Rotation changes the relaxation objective; the rounding ratio must still
be measured against the original objective. -/
theorem score_scaled (c a b d : ℝ) :
    score (c * a) (c * b) (c * d) = c * score a b d + (1 - c) * (3 / 4) := by
  unfold score
  ring

/-- Expected NAE score, once the Gaussian pair-disagreement formula has
been established. This definition itself asserts no probabilistic theorem. -/
def roundedScore (c a b d : ℝ) : ℝ :=
  (Real.arccos (c * a) + Real.arccos (c * b) + Real.arccos (c * d)) / (2 * Real.pi)

/-- Local analytic guarantee, proved by `analytic_bound` in `ZwickAnalyticBound.lean`. -/
def AnalyticBound (c ρ : ℝ) : Prop :=
  ∀ a b d : ℝ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 → -1 ≤ d → d ≤ 1 →
    Local a b d → ρ * score a b d ≤ roundedScore c a b d

/-- Exact Boolean identity behind the pair-disagreement formula. -/
theorem nae_disagreements (x y z : Bool) :
    (if x = y ∧ y = z then (0 : ℚ) else 1) =
      ((if x = y then (0 : ℚ) else 1) + (if y = z then (0 : ℚ) else 1) +
        (if z = x then (0 : ℚ) else 1)) / 2 := by
  cases x <;> cases y <;> cases z <;> norm_num

/-- An additive deterministic-rounding loss of m/10000 fits the budget,
provided the stated solver and expectation guarantees have been proved. -/
theorem precision_budget (m o s e v : ℚ)
    (hm : 0 ≤ m) (ho : (3 / 4 : ℚ) * m ≤ o)
    (hs : (9999 / 10000 : ℚ) * o ≤ s)
    (he : (9086 / 10000 : ℚ) * s ≤ e)
    (hv : e - m / 10000 ≤ v) : (908 / 1000 : ℚ) * o ≤ v := by
  linarith

/-- The affine gadget lift retains the mission's exact threshold. -/
theorem gadget_ratio (m o v : ℚ) (hom : o ≤ m)
    (hv : (908 / 1000 : ℚ) * o ≤ v) :
    (977 / 1000 : ℚ) * (3 * m + o) ≤ 3 * m + v := by
  linarith

end PNPMission.Zwick


