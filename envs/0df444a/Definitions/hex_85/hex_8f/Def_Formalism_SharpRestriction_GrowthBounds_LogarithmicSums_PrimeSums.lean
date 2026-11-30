-- Prove2me | Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:40:54.150916+00:00
-- url     : https://prove2.me/theorems/858fffce-34f0-4a4f-9b48-c71ee327a2fa
-- title:
--   Prime Sums
-- statement:
--   Definitions and structural lemmas for Prime Sums, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeSums.lean

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
def prB (y : ℝ) : Finset ℕ := (Finset.range ⌈y⌉₊).filter Nat.Prime
end Formalism.MainNotions.AuxBlock8.Pf.G5
end


