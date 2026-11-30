-- Prove2me | Definitions.hex_5b.hex_1d.Def_SYK_CLT_Limit_RelativeCLT
-- name    : SYK_CLT_Limit_RelativeCLT
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:35:04.54914+00:00
-- url     : https://prove2.me/theorems/5b1dc867-00be-54c7-be56-9b16780612ca
-- title:
--   Relative CLT
-- statement:
--   Definitions and structural lemmas for Relative CLT, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/RelativeCLT.lean

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
namespace SYK.CLT
end SYK.CLT


