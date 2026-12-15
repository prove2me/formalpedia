-- Prove2me | Definitions.hex_10.hex_03.Def_EbookBridgeC3PubS
-- name    : EbookBridgeC3PubS
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T13:41:24.813761+00:00
-- url     : https://prove2.me/theorems/1003cec2-b8bc-5631-bad6-f83a1a2e0717

import Mathlib
import Definitions.hex_d6.hex_9a.Def_HelfEbookOnly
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


