-- Prove2me | Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCmConstantAddLogDerivativeLeSquareTopBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCmConstantAddLogDerivativeLeSquareTopBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:50:08.836316+00:00
-- url     : https://prove2.me/theorems/f2c0256f-ad04-59fa-879e-d43c86757d47
-- title:
--   Log Cm Constant Add Log Derivative Le Square Top Bound
-- statement:
--   Definitions and structural lemmas for Log Cm Constant Add Log Derivative Le Square Top Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCmConstantAddLogDerivativeLeSquareTopBound.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightOfSizeBound
import Definitions.hex_cf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainNormalisingConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop GlobalTheory.FunObj.SqNum GlobalTheory.CMVal
noncomputable section
namespace GlobalTheory.SizesArch
open Formalism.BasicNotions NumberField
end GlobalTheory.SizesArch
namespace GlobalTheory.SizesArch
open Formalism.BasicNotions NumberField GlobalTheory.ChiGrid
end GlobalTheory.SizesArch


