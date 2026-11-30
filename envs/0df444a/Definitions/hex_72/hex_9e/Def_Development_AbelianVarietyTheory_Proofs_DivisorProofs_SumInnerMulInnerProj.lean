-- Prove2me | Definitions.hex_72.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerMulInnerProj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerMulInnerProj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:44:15.221797+00:00
-- url     : https://prove2.me/theorems/729e2c59-5255-4e48-a4e9-72e83c21fe16
-- title:
--   Sum Inner Mul Inner Proj
-- statement:
--   Definitions and structural lemmas for Sum Inner Mul Inner Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumInnerMulInnerProj.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace GlobalTheory.Pc3
section
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (L : Submodule ℂ U)
  [FiniteDimensional ℂ L]
end
end GlobalTheory.Pc3


