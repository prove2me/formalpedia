-- Prove2me | Definitions.hex_8e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerLiftedCocycleImageEqPicardClassStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerLiftedCocycleImageEqPicardClassStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:13:37.938983+00:00
-- url     : https://prove2.me/theorems/8e5c1aa7-072a-550e-89c1-6fa1d167643a
-- title:
--   Kummer Lifted Cocycle Image Eq Picard Class Statement
-- statement:
--   Definitions and structural lemmas for Kummer Lifted Cocycle Image Eq Picard Class Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerLiftedCocycleImageEqPicardClassStatement.lean

import Mathlib
import Definitions.hex_1f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerLiftedCocycleImageEqPicardClass
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_51.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwZ
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_38.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneralLinearGroupDetMapFinOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KumPic


