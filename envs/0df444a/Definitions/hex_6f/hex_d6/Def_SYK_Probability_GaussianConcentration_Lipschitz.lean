-- Prove2me | Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
-- name    : SYK_Probability_GaussianConcentration_Lipschitz
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:05:08.618556+00:00
-- url     : https://prove2.me/theorems/6fd664fa-1d4a-5220-9076-7f991156647d
-- title:
--   Lipschitz
-- statement:
--   Definitions and structural lemmas for Lipschitz, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Lipschitz.lean

module
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace SYK.GaussianConcentration
end SYK.GaussianConcentration


