-- Prove2me | Definitions.hex_0c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHeckeLBoundedInVerticalStrips
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHeckeLBoundedInVerticalStrips
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:39:30.219743+00:00
-- url     : https://prove2.me/theorems/0c6163d1-0262-5e92-a282-5b435b736d2d
-- title:
--   Completed Hecke LBounded In Vertical Strips
-- statement:
--   Definitions and structural lemmas for Completed Hecke LBounded In Vertical Strips, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletedHeckeLBoundedInVerticalStrips.lean

import Mathlib
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_db.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdealCharacterOfUnitaryHeckeChar
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_08.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TsumIdealMulAbsNormCpowEqExpTsum
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormWt
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLSeriesEqSumPrincipalPartialSeriesStatement
import Definitions.hex_e6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHeckePartialLSeriesEntireBoundedStripsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open Formalism.L2.Host (HChar)
namespace GlobalTheory.HeckeStrip
end GlobalTheory.HeckeStrip


