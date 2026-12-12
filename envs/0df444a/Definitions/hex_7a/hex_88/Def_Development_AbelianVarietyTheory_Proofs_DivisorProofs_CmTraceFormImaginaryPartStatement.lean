-- Prove2me | Definitions.hex_7a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceFormImaginaryPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceFormImaginaryPartStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:04:34.291649+00:00
-- url     : https://prove2.me/theorems/7a88d15a-bd5c-5df4-9256-32ac9d1cb446
-- title:
--   Cm Trace Form Imaginary Part Statement
-- statement:
--   Definitions and structural lemmas for Cm Trace Form Imaginary Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTraceFormImaginaryPartStatement.lean

import Mathlib
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceFormImaginaryPart
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)


