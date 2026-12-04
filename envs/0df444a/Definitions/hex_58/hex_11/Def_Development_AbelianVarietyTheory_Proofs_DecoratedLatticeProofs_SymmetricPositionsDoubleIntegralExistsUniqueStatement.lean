-- Prove2me | Definitions.hex_58.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricPositionsDoubleIntegralExistsUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricPositionsDoubleIntegralExistsUniqueStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:28:16.783747+00:00
-- url     : https://prove2.me/theorems/5811ae66-3720-5784-be92-e151bc12bc2f
-- title:
--   Symmetric Positions Double Integral Exists Unique Statement
-- statement:
--   Definitions and structural lemmas for Symmetric Positions Double Integral Exists Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymmetricPositionsDoubleIntegralExistsUniqueStatement.lean

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricPositionsDoubleIntegralExistsUnique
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


