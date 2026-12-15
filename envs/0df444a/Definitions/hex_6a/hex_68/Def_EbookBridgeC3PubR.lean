-- Prove2me | Definitions.hex_6a.hex_68.Def_EbookBridgeC3PubR
-- name    : EbookBridgeC3PubR
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T10:04:56.914765+00:00
-- url     : https://prove2.me/theorems/6a680d46-12ba-507c-9b55-8dc646d39e0b
-- statement:
--   Ebook bridge package using the renamed Helfgott typeILog variant.

import Mathlib
import Definitions.hex_4e.hex_e8.Def_TGRZ_TypeIDefs2R
import Definitions.hex_3d.hex_61.Def_TG2_Circle
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

/-- `Helfgott.ebook` is definitionally `TernaryGoldbach.e` (both `exp(2πi·x)`); the
`primeExpSum`/`oddSqSum`/`S2` imported from `Def_V2T33_TIIDefs2` use `ebook`, while the
large-sieve and Montgomery lemmas use `e`. This bridge lets `simp` close `ebook = e` goals. -/
@[simp] theorem ebook_eq_e (x : ℝ) : Helfgott.ebook x = TernaryGoldbach.e x := by
  unfold Helfgott.ebook TernaryGoldbach.e
  rfl

end TernaryGoldbach.MinorArcs


