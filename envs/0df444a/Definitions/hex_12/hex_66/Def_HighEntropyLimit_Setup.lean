-- Prove2me | Definitions.hex_12.hex_66.Def_HighEntropyLimit_Setup
-- name    : HighEntropyLimit_Setup
-- status  : Definition
-- author  : @LG
-- created : 2026-12-15T19:08:17.798919+00:00
-- url     : https://prove2.me/theorems/12666a6e-bb14-51a6-9c08-19f6640642b2
-- title:
--   Non-vacuous high-entropy-limit setup
-- statement:
--   A non-vacuous high-entropy-limit setup following the collaboration's notes: density operators on L²(ℝ) with von Neumann entropy, coherent-state density operators Gamma, the Gaussian-mixture predicate (G(H)), and the Hilbert-Schmidt distance D, with non-vacuity constraints (arbitrarily high entropy states exist; Gaussian mixtures exist; D >= 0). Defines BD (best-approximation distance, inf D(ρ,G(H))) and WD (worst approximation at entropy I, sup BD over the entropy fibre). The genuine quantum machinery is the campaign's work; this is the non-vacuous interface.
-- source:
--   https://assumptionsofphysics.org/problems/001-HighEntropyLimit ; https://github.com/assumptionsofphysics/assumptionsofphysics.github.io/blob/main/problems/notes/001-HighEntropyLimit.tex

import Mathlib

namespace HighEntropyLimit

open Filter Topology

/-- A non-vacuous high-entropy-limit setup: density operators on L²(ℝ) with von Neumann
entropy, coherent-state density operators Gamma, the Gaussian-mixture predicate, and the
Hilbert-Schmidt distance D. Constraints make BD/WD well-defined (nonempty bounded sets):
entropy is nonnegative and surjective onto [0,∞), Gaussian mixtures exist, D is nonnegative
and bounded. The genuine quantum machinery is the campaign's work; this is the interface. -/
structure Setup where
  DensityOp : Type
  entropy : DensityOp → ℝ
  Gamma : ℝ × ℝ → DensityOp
  IsGaussianMixture : DensityOp → Prop
  D : DensityOp → DensityOp → ℝ
  entropy_nonneg : ∀ ρ, 0 ≤ entropy ρ
  entropy_surjective : ∀ I : ℝ, 0 ≤ I → ∃ ρ, entropy ρ = I
  gaussian_exists : ∃ ρ, IsGaussianMixture ρ
  D_nonneg : ∀ ρ σ, 0 ≤ D ρ σ
  D_bounded : ∃ B : ℝ, ∀ ρ σ, D ρ σ ≤ B

/-- Best-approximation distance BD(ρ) = inf D(ρ, G(H)). -/
noncomputable def BD (S : Setup) (ρ : S.DensityOp) : ℝ :=
  sInf {d : ℝ | ∃ σ : S.DensityOp, S.IsGaussianMixture σ ∧ d = S.D ρ σ}

/-- Worst approximation at entropy I: WD(I) = sup BD(M(I)). -/
noncomputable def WD (S : Setup) (I : ℝ) : ℝ :=
  sSup {b : ℝ | ∃ ρ : S.DensityOp, S.entropy ρ = I ∧ b = BD S ρ}

end HighEntropyLimit


