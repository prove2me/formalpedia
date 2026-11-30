-- Prove2me | Definitions.hex_80.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsAlt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsAlt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:11:31.067344+00:00
-- url     : https://prove2.me/theorems/806cfabf-bfac-4133-a27c-cd20df3b4185
-- title:
--   Imports Alt
-- statement:
--   Definitions and structural lemmas for Imports Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsAlt.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
namespace GlobalTheory.ValuativeQuotient
attribute [local instance] Algebra.TensorProduct.rightAlgebra
end GlobalTheory.ValuativeQuotient


