-- Prove2me | Definitions.hex_de.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarEtaleIntegralClosureRootUniformizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarEtaleIntegralClosureRootUniformizer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:04:15.590888+00:00
-- url     : https://prove2.me/theorems/de74f21c-d3f4-5932-9e8b-fa0af8bab229
-- title:
--   Abhyankar Etale Integral Closure Root Uniformizer
-- statement:
--   Definitions and structural lemmas for Abhyankar Etale Integral Closure Root Uniformizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarEtaleIntegralClosureRootUniformizer.lean

import Mathlib
import Definitions.hex_d2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarDvrOfIsSeparableStatement
import Definitions.hex_47.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureTensorOfEtaleOfIsIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct


