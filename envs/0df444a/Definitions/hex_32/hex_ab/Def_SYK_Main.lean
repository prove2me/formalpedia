-- Prove2me | Definitions.hex_32.hex_ab.Def_SYK_Main
-- name    : SYK_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:37:10.34238+00:00
-- url     : https://prove2.me/theorems/32ab59a2-f877-5a5c-8135-4405f61d3518
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Main.lean

module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Mathlib.Analysis.Matrix.Normed
public import Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
public import Theorems.hex_11.hex_52.Thm_SYK_CLT_normalizedQuadraticSum_measurable
attribute [local fun_prop] SYK.CLT.centeredGaussianSquare_measurable
attribute [local fun_prop] SYK.CLT.normalizedQuadraticSum_measurable


set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
namespace SYK.CLT.GaussianSYK
noncomputable section
structure MajoranaOperators (N : ℕ) (d : Type) [Fintype d] [DecidableEq d] where
  /-- One matrix for each of the `N` generators. -/
  ψ : Fin N → Matrix d d ℂ
  /-- The matrices are self-adjoint. -/
  self_adjoint : ∀ i, star (ψ i) = ψ i
  /-- The canonical anticommutation relations. -/
  anticommutation : ∀ i j, ψ i * ψ j + ψ j * ψ i = if i = j then 2 else 0
structure Model (q : ℕ) where
  /-- Even interaction order. -/
  q_even : Even q
  /-- The interaction order is at least four. -/
  q_ge_four : 4 ≤ q
  /-- Number of generators in each system. -/
  N : ℕ → ℕ
  /-- Each system has even size. -/
  N_even : ∀ n, Even (N n)
  /-- Every size supports the interaction order. -/
  q_le_N : ∀ n, q ≤ N n
  /-- The sizes tend to infinity. -/
  N_tendsto : Tendsto N atTop atTop
  /-- Matrix basis index type at each size. -/
  d : ℕ → Type
  /-- Finite-dimensional representations. -/
  fintype : ∀ n, Fintype (d n)
  /-- Decidable equality for matrix operations. -/
  decidableEq : ∀ n, DecidableEq (d n)
  /-- Positive representation dimensions. -/
  nonempty : ∀ n, Nonempty (d n)
  /-- Majorana matrices satisfying the displayed relations. -/
  majorana : ∀ n,
    letI := fintype n
    letI := decidableEq n
    MajoranaOperators (N n) (d n)
attribute [instance] Model.fintype Model.decidableEq Model.nonempty
abbrev InteractionLabels (N q : ℕ) := {I : Finset (Fin N) // I.card = q}
abbrev Couplings (N q : ℕ) := EuclideanSpace ℝ (InteractionLabels N q)
def disorderLaw (N q : ℕ) : Measure (Couplings N q) :=
  (Measure.pi fun _ : InteractionLabels N q ↦ gaussianReal 0 1).map (WithLp.toLp 2)
instance (N q : ℕ) : IsProbabilityMeasure (disorderLaw N q) := by
  unfold disorderLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)
variable {q : ℕ} (S : Model q)
def Model.couplingScale (n : ℕ) : ℝ :=
  Real.sqrt ((q - 1).factorial / (S.N n : ℝ) ^ (q - 1))
def Model.interactionOperator (n : ℕ) (I : InteractionLabels (S.N n) q) :
    Matrix (S.d n) (S.d n) ℂ :=
  Complex.I ^ (q / 2) • ((I.1.sort (· ≤ ·)).map (S.majorana n).ψ).prod
def Model.H (n : ℕ) (g : Couplings (S.N n) q) : Matrix (S.d n) (S.d n) ℂ :=
  ∑ I : InteractionLabels (S.N n) q,
    ((S.couplingScale n * g I : ℝ) : ℂ) • S.interactionOperator n I
def Model.Z (β : ℝ) (n : ℕ) (g : Couplings (S.N n) q) : ℝ :=
  (Matrix.trace (NormedSpace.exp (-(β : ℂ) • S.H n g)) /
    (Fintype.card (S.d n) : ℂ)).re
def Model.meanZ (β : ℝ) (n : ℕ) : ℝ :=
  ∫ g, S.Z β n g ∂disorderLaw (S.N n) q
def Model.meanLogZ (β : ℝ) (n : ℕ) : ℝ :=
  ∫ g, Real.log (S.Z β n g) ∂disorderLaw (S.N n) q
def Model.varianceZ (β : ℝ) (n : ℕ) : ℝ :=
  ∫ g, (S.Z β n g - S.meanZ β n) ^ 2 ∂disorderLaw (S.N n) q
structure AnnealedInput (q : ℕ) (S : Model q) where
  /-- Limiting annealed pressure. -/
  ℓ : ℝ → ℝ
  /-- Evenness. -/
  even : ∀ β : ℝ, ℓ (-β) = ℓ β
  /-- Convexity on the whole real line. -/
  convex : ConvexOn ℝ Set.univ ℓ
  /-- Continuous differentiability. -/
  contDiff_one : ContDiff ℝ 1 ℓ
  /-- Locally uniform convergence of the annealed pressure. -/
  pressure_limit : TendstoLocallyUniformlyOn
    (fun n β ↦ Real.log (S.meanZ β n) / (S.N n : ℝ)) ℓ atTop Set.univ
  /-- Locally uniform convergence of its temperature derivative. -/
  derivative_limit : TendstoLocallyUniformlyOn
    (fun n β ↦ deriv (fun b ↦ Real.log (S.meanZ b n)) β / (S.N n : ℝ))
    (deriv ℓ) atTop Set.univ
  /-- Nondegeneracy at every nonzero real inverse temperature. -/
  sign : ∀ β : ℝ, β ≠ 0 → 0 < β * deriv ℓ β
def limitVariance (ℓ : ℝ → ℝ) (β : ℝ) : ℝ≥0 :=
  ⟨(q.factorial : ℝ) / 2 * β ^ 2 * (deriv ℓ β) ^ 2, by positivity⟩
def PartitionCLTAt (ℓ : ℝ → ℝ) (β : ℝ) : Prop :=
  TendstoInDistribution
    (fun n (g : Couplings (S.N n) q) ↦
      (S.N n : ℝ) ^ (q / 2 - 1) * (S.Z β n g / S.meanZ β n - 1))
    atTop (fun x : ℝ ↦ x) (fun n ↦ disorderLaw (S.N n) q)
    (gaussianReal 0 (limitVariance (q := q) ℓ β)) ∧
  0 < limitVariance (q := q) ℓ β ∧ (∀ n, 0 < S.varianceZ β n) ∧
  TendstoInDistribution
    (fun n (g : Couplings (S.N n) q) ↦
      (S.Z β n g - S.meanZ β n) / Real.sqrt (S.varianceZ β n))
    atTop (fun x : ℝ ↦ x) (fun n ↦ disorderLaw (S.N n) q) (gaussianReal 0 1)
def LogPartitionCLTAt (ℓ : ℝ → ℝ) (β : ℝ) : Prop :=
  TendstoInDistribution
    (fun n (g : Couplings (S.N n) q) ↦
      (S.N n : ℝ) ^ (q / 2 - 1) * (Real.log (S.Z β n g) - S.meanLogZ β n))
    atTop (fun x : ℝ ↦ x) (fun n ↦ disorderLaw (S.N n) q)
    (gaussianReal 0 (limitVariance (q := q) ℓ β))
end
end SYK.CLT.GaussianSYK


