-- Prove2me | Definitions.hex_30.hex_14.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_Sector
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_Sector
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:37:43.331785+00:00
-- url     : https://prove2.me/theorems/30144846-5bcf-4e09-9cfc-40504c9bfe98
-- title:
--   Sector
-- statement:
--   Definitions and structural lemmas for Sector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/Sector.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
namespace UpperTheory.Ram.Sector
noncomputable def sec (w : ℕ) (z : ℂ) : ℕ := ⌊(w : ℝ) * arg z / (2 * Real.pi)⌋₊
end UpperTheory.Ram.Sector


