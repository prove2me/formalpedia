-- Prove2me | Definitions.hex_a4.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSqLeSumLintegralEnormSqOfPointwiseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSqLeSumLintegralEnormSqOfPointwiseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T23:05:24.535484+00:00
-- url     : https://prove2.me/theorems/a48ab071-1605-5ace-8f9e-145c45a3dc16
-- title:
--   Integral Sq Le Sum Lintegral Enorm Sq Of Pointwise Statement
-- statement:
--   Definitions and structural lemmas for Integral Sq Le Sum Lintegral Enorm Sq Of Pointwise Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSqLeSumLintegralEnormSqOfPointwiseStatement.lean

import Mathlib
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSqLeSumLintegralEnormSqOfPointwise
import Mathlib
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical


