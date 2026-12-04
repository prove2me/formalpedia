-- Prove2me | Definitions.hex_50.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselStepPositionOneFiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselStepPositionOneFiniteStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:16:42.658377+00:00
-- url     : https://prove2.me/theorems/50e855d6-d3bd-580f-a501-8b8bb3f936f1
-- title:
--   Bessel Step Position One Finite Statement
-- statement:
--   Definitions and structural lemmas for Bessel Step Position One Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselStepPositionOneFiniteStatement.lean

import Mathlib
import Definitions.hex_cf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselStepPositionOneFinite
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


