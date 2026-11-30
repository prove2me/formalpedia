-- Prove2me | Definitions.hex_cc.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeCountAlongFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeCountAlongFamilyStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:13:43.233038+00:00
-- url     : https://prove2.me/theorems/cc4e9fd9-1f7e-51c4-8e4a-569b7cdf2975
-- title:
--   Admissible Degree Count Along Family Statement
-- statement:
--   Definitions and structural lemmas for Admissible Degree Count Along Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleDegreeCountAlongFamilyStatement.lean

import Mathlib
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeCountAlongFamily
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical


