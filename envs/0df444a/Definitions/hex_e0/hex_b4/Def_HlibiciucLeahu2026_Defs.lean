-- Prove2me | Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
-- name    : HlibiciucLeahu2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T17:59:53.097074+00:00
-- url     : https://prove2.me/theorems/e0b40323-2e78-5ef3-8d9b-051dc70f9cda
-- title:
--   Cdfs, joint and min-max cdfs, the midpoint M, magnitude |A|, roots u±, feasibility, admissibility, independent extrema, branches, discriminant, log-logistic cdf
-- statement:
--   IsCDF F: monotone, right-continuous, limits 0 at -∞ and 1 at +∞. For a law μ on ℝ²: cdfOf, jointCdf H(x, y) = μ((-∞,x]×(-∞,y]), minMaxCdf K(w, z) = μ{min ≤ w, max ≤ z}, cdfX, cdfY, cdfMin FW, cdfMax FZ. midM M = (FW + FZ)/2; absA |A| = sqrt(M² - FZ); uPlus = M + |A|, uMinus = M - |A|. Feasible: FZ ≤ M² everywhere. Admissible: feasible and u± both monotone. IndepExtrema FX FY FW FZ: FW = FX + FY - FX FY and FZ = FX FY (eq. 4.1). branch σ = σ |A|. disc(u, v) = (u + v)² - 4v. logLogistic α β t = 1/(1 + (α/t)^β).
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Sections 2 to 5

import Mathlib

/-!
# Definitions for Hlibiciuc and Leahu (2026), "Latent Bivariate Laws from Pairwise Min-Max:
Identification and Reconstruction", arXiv:2612.15757.

A latent labeled pair `(X, Y)` has law `μ` on `ℝ × ℝ`. One observes only the minimum
`W = min X Y` and the maximum `Z = max X Y`. Cumulative distribution functions (cdfs) are real
functions `ℝ → ℝ`. The marginal-only problem (Section 4.2 to 4.4) works with the two extrema
cdfs `FW`, `FZ` and their midpoint `M = (FW + FZ) / 2`.
-/

open MeasureTheory Filter Topology

namespace HlibiciucLeahu2026

/-- A real function is a cumulative distribution function: nondecreasing, right-continuous,
with limit `0` at `-∞` and `1` at `+∞`. -/
def IsCDF (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ (∀ x, ContinuousWithinAt F (Set.Ici x) x) ∧
    Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1)

/-- The cdf of a law on `ℝ`: `t ↦ Pr(X ≤ t)`. -/
noncomputable def cdfOf (μ : Measure ℝ) (t : ℝ) : ℝ := μ.real (Set.Iic t)

/-- The joint cdf `H(x, y) = Pr(X ≤ x, Y ≤ y)` of a law on `ℝ × ℝ`. -/
noncomputable def jointCdf (μ : Measure (ℝ × ℝ)) (x y : ℝ) : ℝ :=
  μ.real (Set.Iic x ×ˢ Set.Iic y)

/-- The observed min-max cdf `K(w, z) = Pr(min X Y ≤ w, max X Y ≤ z)`. -/
noncomputable def minMaxCdf (μ : Measure (ℝ × ℝ)) (w z : ℝ) : ℝ :=
  μ.real {p : ℝ × ℝ | min p.1 p.2 ≤ w ∧ max p.1 p.2 ≤ z}

/-- `FX(t) = Pr(X ≤ t)`. -/
noncomputable def cdfX (μ : Measure (ℝ × ℝ)) (t : ℝ) : ℝ := μ.real {p : ℝ × ℝ | p.1 ≤ t}

/-- `FY(t) = Pr(Y ≤ t)`. -/
noncomputable def cdfY (μ : Measure (ℝ × ℝ)) (t : ℝ) : ℝ := μ.real {p : ℝ × ℝ | p.2 ≤ t}

/-- `FW(t) = Pr(min X Y ≤ t)`. -/
noncomputable def cdfMin (μ : Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  μ.real {p : ℝ × ℝ | min p.1 p.2 ≤ t}

/-- `FZ(t) = Pr(max X Y ≤ t)`. -/
noncomputable def cdfMax (μ : Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  μ.real {p : ℝ × ℝ | max p.1 p.2 ≤ t}

/-- The midpoint `M(t) = (FW(t) + FZ(t)) / 2`. -/
noncomputable def midM (FW FZ : ℝ → ℝ) (t : ℝ) : ℝ := (FW t + FZ t) / 2

/-- The magnitude `|A|(t) = sqrt(M(t)^2 - FZ(t))` (Section 4.2; `Real.sqrt` of a negative
number is `0`, so it is meaningful only under feasibility). -/
noncomputable def absA (FW FZ : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (midM FW FZ t ^ 2 - FZ t)

/-- The upper root `u₊ = M + |A|`. -/
noncomputable def uPlus (FW FZ : ℝ → ℝ) (t : ℝ) : ℝ := midM FW FZ t + absA FW FZ t

/-- The lower root `u₋ = M - |A|`. -/
noncomputable def uMinus (FW FZ : ℝ → ℝ) (t : ℝ) : ℝ := midM FW FZ t - absA FW FZ t

/-- Definition 4.1 (feasibility), condition (4.8): `M(t)^2 ≥ FZ(t)` for all `t`. -/
def Feasible (FW FZ : ℝ → ℝ) : Prop := ∀ t, FZ t ≤ midM FW FZ t ^ 2

/-- Definition 4.2 (admissibility): feasible, with both roots `u₊`, `u₋` nondecreasing. -/
def Admissible (FW FZ : ℝ → ℝ) : Prop :=
  Feasible FW FZ ∧ Monotone (uPlus FW FZ) ∧ Monotone (uMinus FW FZ)

/-- Equation (4.1): the extrema cdfs of independent `X`, `Y` with cdfs `FX`, `FY`. -/
def IndepExtrema (FX FY FW FZ : ℝ → ℝ) : Prop :=
  ∀ t, FW t = FX t + FY t - FX t * FY t ∧ FZ t = FX t * FY t

/-- The branch function `B_σ(t) = σ(t) |A(t)|` of (4.13). -/
noncomputable def branch (FW FZ : ℝ → ℝ) (σ : ℝ → ℝ) (t : ℝ) : ℝ := σ t * absA FW FZ t

/-- The discriminant `D(u, v) = (u + v)^2 - 4 v` of Section 5.2. -/
def disc (u v : ℝ) : ℝ := (u + v) ^ 2 - 4 * v

/-- The log-logistic cdf `F(t) = 1 / (1 + (α / t)^β)` for `t > 0` (Example 4.1). -/
noncomputable def logLogistic (α β t : ℝ) : ℝ := 1 / (1 + (α / t) ^ β)

end HlibiciucLeahu2026


