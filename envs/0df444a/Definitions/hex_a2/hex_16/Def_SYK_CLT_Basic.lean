-- Prove2me | Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
-- name    : SYK_CLT_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:01:52.586488+00:00
-- url     : https://prove2.me/theorems/a216cae2-416f-5149-b13a-bb3b62d7112a
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
namespace SYK.CLT
structure Setting (q : ℕ) where
  /-- The interaction order is even. -/
  q_even : Even q
  /-- The CLT regime has interaction order at least four. -/
  q_ge_four : 4 ≤ q
  /-- Number of Majorana generators in each model. -/
  N : ℕ → ℕ
  /-- Each model has even size. -/
  N_even : ∀ n, Even (N n)
  /-- Each size supports a `q`-body interaction. -/
  q_le_N : ∀ n, q ≤ N n
  /-- The system sizes tend to infinity. -/
  N_tendsto : Tendsto N atTop atTop
  /-- Matrix basis index type, allowed to vary with system size. -/
  d : ℕ → Type
  /-- Each representation is finite dimensional. -/
  fintype : ∀ n, Fintype (d n)
  /-- Decidable equality for matrix multiplication. -/
  decidableEq : ∀ n, DecidableEq (d n)
  /-- Each representation has positive dimension. -/
  nonempty : ∀ n, Nonempty (d n)
  /-- The Majorana generators with the shared adjoint and CAR conventions. -/
  majorana : ∀ n,
    letI := fintype n
    letI := decidableEq n
    MajoranaSystem (N n) (Matrix (d n) (d n) ℂ)
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty
namespace Setting
variable {q : ℕ} (S : Setting q)
@[expose] def params (n : ℕ) : Params where
  N := S.N n
  q := q
  q_even := S.q_even
  q_pos := lt_of_lt_of_le (by decide : 0 < 4) S.q_ge_four
  q_le_N := S.q_le_N n
@[expose] noncomputable def Z (β : ℝ) (n : ℕ) : CouplingSpace (S.N n) q → ℝ :=
  realPartitionFunction (S.params n) (S.majorana n) β
@[expose] noncomputable def meanZ (β : ℝ) (n : ℕ) : ℝ :=
  ∫ g, S.Z β n g ∂standardGaussianMeasure (S.N n) q
@[expose] noncomputable def Y (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) : ℝ :=
  S.Z β n g / S.meanZ β n
@[expose] noncomputable def meanLogZ (β : ℝ) (n : ℕ) : ℝ :=
  ∫ g, Real.log (S.Z β n g) ∂standardGaussianMeasure (S.N n) q
@[expose] def fluctuationScale (n : ℕ) : ℝ := (S.N n : ℝ) ^ (q / 2 - 1)
@[expose] noncomputable def relativeFluctuation (β : ℝ) (n : ℕ)
    (g : CouplingSpace (S.N n) q) : ℝ :=
  S.fluctuationScale n * (S.Y β n g - 1)
@[expose] noncomputable def logFluctuation (β : ℝ) (n : ℕ)
    (g : CouplingSpace (S.N n) q) : ℝ :=
  S.fluctuationScale n * (Real.log (S.Z β n g) - S.meanLogZ β n)
@[expose] noncomputable def varianceZ (β : ℝ) (n : ℕ) : ℝ :=
  variance (S.Z β n) (standardGaussianMeasure (S.N n) q)
@[expose] noncomputable def standardizedFluctuation (β : ℝ) (n : ℕ)
    (g : CouplingSpace (S.N n) q) : ℝ :=
  (S.Z β n g - S.meanZ β n) / Real.sqrt (S.varianceZ β n)
@[expose] noncomputable def annealedFreeEnergy (β : ℝ) (n : ℕ) : ℝ :=
  Real.log (S.meanZ β n) / (S.N n : ℝ)
end Setting
structure AnnealedInput (q : ℕ) (S : Setting q) where
  /-- The limiting annealed pressure `ℓ_q`. -/
  ℓ : ℝ → ℝ
  /-- `ℓ_q` is even. -/
  even : ∀ β : ℝ, ℓ (-β) = ℓ β
  /-- `ℓ_q` is convex on the real line. -/
  convex : ConvexOn ℝ Set.univ ℓ
  /-- `ℓ_q` is continuously differentiable. -/
  contDiff_one : ContDiff ℝ 1 ℓ
  /-- The annealed free energies converge to `ℓ_q` locally uniformly on `ℝ`. -/
  pressure_limit : TendstoLocallyUniformlyOn
    (fun n β ↦ S.annealedFreeEnergy β n) ℓ atTop Set.univ
  /-- The normalized derivatives of `log E Z` converge to `ℓ_q'` locally uniformly on `ℝ`. -/
  derivative_limit : TendstoLocallyUniformlyOn
    (fun n β ↦ deriv (fun b ↦ Real.log (S.meanZ b n)) β / (S.N n : ℝ))
    (deriv ℓ) atTop Set.univ
  /-- `β ℓ_q'(β) > 0` for every nonzero inverse temperature `β`. -/
  sign : ∀ β : ℝ, β ≠ 0 → 0 < β * deriv ℓ β
@[expose] noncomputable def limitVariance (q : ℕ) (ℓ : ℝ → ℝ) (β : ℝ) : ℝ≥0 :=
  ⟨(q.factorial : ℝ) / 2 * β ^ 2 * (deriv ℓ β) ^ 2, by positivity⟩
end SYK.CLT


