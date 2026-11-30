-- Prove2me | Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeGeOfTwistedSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeGeOfTwistedSection
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:56:21.947729+00:00
-- url     : https://prove2.me/theorems/611342bf-ffec-59a2-9cce-2529c6317ed7
-- title:
--   Line Degree Ge Of Twisted Section
-- statement:
--   Definitions and structural lemmas for Line Degree Ge Of Twisted Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDegreeGeOfTwistedSection.lean

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_a8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAtOfNe
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef Polynomial
set_option autoImplicit false
namespace GlobalTheory.Nef.LineBound
end GlobalTheory.Nef.LineBound


