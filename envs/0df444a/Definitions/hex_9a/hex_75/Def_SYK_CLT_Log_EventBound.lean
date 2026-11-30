-- Prove2me | Definitions.hex_9a.hex_75.Def_SYK_CLT_Log_EventBound
-- name    : SYK_CLT_Log_EventBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:35:04.01526+00:00
-- url     : https://prove2.me/theorems/9a75fd01-4b66-5e94-b956-643a8b52fe96
-- title:
--   Event Bound
-- statement:
--   Definitions and structural lemmas for Event Bound, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/EventBound.lean

module
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Definitions.hex_e8.hex_b9.Def_SYK_CLT_Quadratic_IndependentFourthMoment
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
namespace SYK.CLT
end SYK.CLT


