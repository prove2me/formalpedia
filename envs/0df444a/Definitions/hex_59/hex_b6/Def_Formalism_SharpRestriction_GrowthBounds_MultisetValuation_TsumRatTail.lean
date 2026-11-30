-- Prove2me | Definitions.hex_59.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TsumRatTail
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TsumRatTail
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:30:33.95405+00:00
-- url     : https://prove2.me/theorems/59b6033a-1079-409f-8e31-b8dcc1b2f4b7
-- title:
--   Tsum Rat Tail
-- statement:
--   Definitions and structural lemmas for Tsum Rat Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TsumRatTail.lean

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
def fqT (P : ℕ) (α : ℤ) (c : ℕ → ℤ) (Ds : Finset ℕ) (e : ℕ) : ℚ :=
  if 2 * e + 1 ∈ Ds then 0 else max ((α : ℚ) / (P : ℚ) ^ (2 * e + 1) - (c e : ℚ)) 0
end Formalism.MainNotions.FormalGroupSystem.Pf


