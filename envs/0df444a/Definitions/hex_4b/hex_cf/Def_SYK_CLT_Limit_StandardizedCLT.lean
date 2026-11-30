-- Prove2me | Definitions.hex_4b.hex_cf.Def_SYK_CLT_Limit_StandardizedCLT
-- name    : SYK_CLT_Limit_StandardizedCLT
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:36:04.016163+00:00
-- url     : https://prove2.me/theorems/4bcfee7e-8d8b-5be2-b0c8-112dec2201ce
-- title:
--   Standardized CLT
-- statement:
--   Definitions and structural lemmas for Standardized CLT, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/StandardizedCLT.lean

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_d2.hex_2f.Def_SYK_CLT_Limit_FiniteVariancePositivity
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
public import Definitions.hex_07.hex_23.Def_SYK_Probability_DistributionTransfer
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
open SYK.Probability
namespace SYK.CLT
end SYK.CLT


