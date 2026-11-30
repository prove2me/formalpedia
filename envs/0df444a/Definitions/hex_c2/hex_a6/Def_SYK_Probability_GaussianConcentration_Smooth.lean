-- Prove2me | Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
-- name    : SYK_Probability_GaussianConcentration_Smooth
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:04:37.443594+00:00
-- url     : https://prove2.me/theorems/c2a6dbf2-11a1-5ffa-9c28-5108f99c55b9
-- title:
--   Smooth
-- statement:
--   Definitions and structural lemmas for Smooth, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Smooth.lean

module
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open intervalIntegral
namespace SYK.GaussianConcentration
variable {ι : Type*} [Fintype ι]
end SYK.GaussianConcentration


