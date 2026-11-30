-- Prove2me | Definitions.hex_f5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyEqualOrUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyEqualOrUnit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:29:53.582158+00:00
-- url     : https://prove2.me/theorems/f55a46f1-73ff-5a85-8044-8675bc9b7bea
-- title:
--   Locally Equal Or Unit
-- statement:
--   Definitions and structural lemmas for Locally Equal Or Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyEqualOrUnit.lean

import Mathlib
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPairDichotomy
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct


