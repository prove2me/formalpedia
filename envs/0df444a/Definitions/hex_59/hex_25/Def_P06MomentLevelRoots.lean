-- Prove2me | Definitions.hex_59.hex_25.Def_P06MomentLevelRoots
-- name    : P06MomentLevelRoots
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T23:46:34.087592+00:00
-- url     : https://prove2.me/theorems/592546a5-4efe-5c46-b731-12aa630830e4
-- title:
--   Chebyshev moment thresholds on a cosine mesh
-- statement:
--   The numerator is U_m(x)−κ²U_{m−2}(x), with U the Chebyshev polynomial of the second kind. Mesh points are cos(jπ/m).
-- source:
--   P06 continuous bounded-moment auxiliary model; no claim about the general IPS problem or research priority.

module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Real.Basic

@[expose] public section
noncomputable section
namespace P06ThresholdCells

def numerator (m : ℕ) (κ x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x -
    κ^2 * (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x

def mesh (m j : ℕ) : ℝ := Real.cos (Real.pi * j / m)

def HasUniqueLevelRoot (m j : ℕ) (κ level : ℝ) : Prop :=
  ∃! x, x ∈ Set.Ioo (mesh m (j+1)) (mesh m j) ∧ numerator m κ x = level

def levelPolynomial (m : ℕ) (κ level : ℝ) : Polynomial ℝ :=
  Polynomial.C (((2 : ℝ)^m)⁻¹) *
    (Polynomial.Chebyshev.U ℝ (m : ℤ) -
      Polynomial.C (κ^2) * Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)) -
    Polynomial.C (level/(2:ℝ)^m)

def AllRootsRealSimple (m : ℕ) (κ level : ℝ) : Prop :=
  (levelPolynomial m κ level).Splits ∧ (levelPolynomial m κ level).roots.Nodup

def ThresholdsInterlace (m j : ℕ) (κ : ℝ) : Prop :=
  0 < κ → ∀ p q : ℝ,
    p ∈ Set.Ioo (mesh m (j+1)) (mesh m j) ∧ numerator m κ p = 2*κ →
    q ∈ Set.Ioo (mesh m (j+1)) (mesh m j) ∧ numerator m κ q = -2*κ →
    (((-1:ℝ)^j = 1 → q < p) ∧ ((-1:ℝ)^j = -1 → p < q))
end P06ThresholdCells
end


