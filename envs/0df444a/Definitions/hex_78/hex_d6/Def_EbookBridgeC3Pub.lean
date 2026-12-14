-- Prove2me | Definitions.hex_78.hex_d6.Def_EbookBridgeC3Pub
-- name    : EbookBridgeC3Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T02:08:33.630726+00:00
-- url     : https://prove2.me/theorems/78d6192c-e578-5f74-8725-3004d0f7e742
-- title:
--   EbookBridgeC3 (public mirror)
-- statement:
--   Public mirror of axiom-free definition pack EbookBridgeC3 for verify import.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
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


