-- Prove2me | Definitions.hex_cc.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CwContIntegralCommStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CwContIntegralCommStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:04:46.658594+00:00
-- url     : https://prove2.me/theorems/ccb2899f-2cb4-5298-86f6-99edc746846b
-- title:
--   Cw Cont Integral Comm Statement
-- statement:
--   Definitions and structural lemmas for Cw Cont Integral Comm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CwContIntegralCommStatement.lean

import Mathlib
import Definitions.hex_0b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CwContIntegralComm
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory
open scoped InnerProductSpace ENNReal


