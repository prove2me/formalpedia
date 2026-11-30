-- Prove2me | Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
-- name    : SYK_Probability_GaussianChaos_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:56:19.004783+00:00
-- url     : https://prove2.me/theorems/231bdf73-039a-533a-9903-f02e24ecfed4
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean

module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
@[expose] noncomputable def hermiteMulti {ι : Type*} [Fintype ι] (α : ι → ℕ) (g : ι → ℝ) : ℝ :=
  ∏ I, Polynomial.aeval (g I) (Polynomial.hermite (α I))
@[expose] noncomputable def gaussianCouplings (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1
instance gaussianCouplings_isProbability (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussianCouplings ι) := by
  unfold gaussianCouplings
  infer_instance
end SYK.GaussianChaos


