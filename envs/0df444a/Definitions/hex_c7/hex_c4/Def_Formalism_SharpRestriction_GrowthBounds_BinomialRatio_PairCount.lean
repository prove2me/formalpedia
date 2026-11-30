-- Prove2me | Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T20:55:04.064501+00:00
-- url     : https://prove2.me/theorems/c7c457de-9919-553a-9109-c4d039115571
-- title:
--   Pair Count
-- statement:
--   Definitions and structural lemmas for Pair Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairCount.lean

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
def pcU (n : ℕ) : ℕ := if n = 0 then 0 else n / 2 + 1
def pcL (n : ℕ) : ℕ := (n - 1) / 2
def pcPosition (K s q : ℕ) : ℕ := if q < s + 1 then q else K - (2 * s + 1 - q)
def pcEnc (K s : ℕ) (v : Fin K → ℤ) (q : Fin (2 * s + 1)) : ℤ :=
  if h : pcPosition K s q.val < K then v ⟨_, h⟩ else 0
end Formalism.MainNotions.ColumnSystems.Pf


