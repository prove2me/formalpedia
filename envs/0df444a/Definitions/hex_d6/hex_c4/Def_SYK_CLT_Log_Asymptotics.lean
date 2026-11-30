-- Prove2me | Definitions.hex_d6.hex_c4.Def_SYK_CLT_Log_Asymptotics
-- name    : SYK_CLT_Log_Asymptotics
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:35:51.636229+00:00
-- url     : https://prove2.me/theorems/d6c40cd8-210f-58a0-8f22-4a2a73364be8
-- title:
--   Asymptotics
-- statement:
--   Definitions and structural lemmas for Asymptotics, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean

module
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
public import Definitions.hex_9a.hex_75.Def_SYK_CLT_Log_EventBound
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


