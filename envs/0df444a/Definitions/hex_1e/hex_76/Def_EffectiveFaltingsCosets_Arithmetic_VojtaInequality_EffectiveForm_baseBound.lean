-- Prove2me | Definitions.hex_1e.hex_76.Def_EffectiveFaltingsCosets_Arithmetic_VojtaInequality_EffectiveForm_baseBound
-- name    : EffectiveFaltingsCosets_Arithmetic_VojtaInequality_EffectiveForm_baseBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:17.124561+00:00
-- url     : https://prove2.me/theorems/1e769e96-e083-51e5-81d1-4840ad137d7e
-- title:
--   Base bound
-- statement:
--   A natural number bound combining $(k+2)^{k+2}$ with a sum over $j\le k$ involving $B$ and a block size function.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:373

import Mathlib
import Definitions.hex_64.hex_61.Def_EffectiveFaltingsCosets_Arithmetic_blockSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace Arithmetic.VojtaInequality.EffectiveForm

def baseBound (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)


