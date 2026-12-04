-- Prove2me | Definitions.hex_43.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvariantIntegralSuccPositionEqExchangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvariantIntegralSuccPositionEqExchangeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:15:00.383085+00:00
-- url     : https://prove2.me/theorems/43905ca2-2581-517e-aadb-f9afe8dee0d5
-- title:
--   Invariant Integral Succ Position Eq Exchange Statement
-- statement:
--   Definitions and structural lemmas for Invariant Integral Succ Position Eq Exchange Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InvariantIntegralSuccPositionEqExchangeStatement.lean

import Mathlib
import Definitions.hex_ed.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvariantIntegralSuccPositionEqExchange
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO rescale)


