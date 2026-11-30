-- Prove2me | Definitions.hex_77.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeries
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeries
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:48:06.793536+00:00
-- url     : https://prove2.me/theorems/770e48e2-13bb-41bf-b653-13a10b2c25ac
-- title:
--   Nilpotent Exp Log Series
-- statement:
--   Definitions and structural lemmas for Nilpotent Exp Log Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentExpLogSeries.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset
namespace GlobalTheory.NilpExpLog
noncomputable def logPoly (D : ℕ) : ℚ[X] :=
  ∑ j ∈ range D, C ((-1 : ℚ) ^ j / ((j : ℚ) + 1)) * X ^ (j + 1)
noncomputable def expPoly (D : ℕ) : ℚ[X] :=
  ∑ i ∈ range D, C ((i.factorial : ℚ)⁻¹) * X ^ i
end GlobalTheory.NilpExpLog


