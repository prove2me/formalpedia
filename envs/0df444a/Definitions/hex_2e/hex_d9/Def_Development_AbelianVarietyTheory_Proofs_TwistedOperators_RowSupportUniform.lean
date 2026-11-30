-- Prove2me | Definitions.hex_2e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowSupportUniform
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowSupportUniform
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T21:00:10.400365+00:00
-- url     : https://prove2.me/theorems/2ed9d40f-23eb-48fb-a4e1-ffab5d41850d
-- title:
--   Row Support Uniform
-- statement:
--   Definitions and structural lemmas for Row Support Uniform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowSupportUniform.lean

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeSupportAndFourierRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
open Filter Topology
noncomputable section
namespace GlobalTheory.RootEx.RowSupport
open GlobalTheory.RootEx.ExchangeSupport
end GlobalTheory.RootEx.RowSupport


