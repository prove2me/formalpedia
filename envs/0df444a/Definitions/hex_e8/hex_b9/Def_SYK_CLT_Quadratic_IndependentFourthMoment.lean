-- Prove2me | Definitions.hex_e8.hex_b9.Def_SYK_CLT_Quadratic_IndependentFourthMoment
-- name    : SYK_CLT_Quadratic_IndependentFourthMoment
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:09:22.963927+00:00
-- url     : https://prove2.me/theorems/e8b984ef-23ab-5017-9794-5309e29af65f
-- title:
--   Independent Fourth Moment
-- statement:
--   Definitions and structural lemmas for Independent Fourth Moment, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/IndependentFourthMoment.lean

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Definitions.hex_34.hex_03.Def_SYK_Probability_IndependentMoments
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
namespace SYK.CLT
section GaussianSums
variable {ι : Type*} [Fintype ι]
noncomputable def centeredSquareSum (s : Finset ι) (g : ι → ℝ) : ℝ :=
  ∑ i ∈ s, centeredGaussianSquare (g i)
end GaussianSums
end SYK.CLT


