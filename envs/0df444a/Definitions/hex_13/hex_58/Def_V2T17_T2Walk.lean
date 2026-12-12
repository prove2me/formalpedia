-- Prove2me | Definitions.hex_13.hex_58.Def_V2T17_T2Walk
-- name    : V2T17_T2Walk
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T00:19:29.089002+00:00
-- url     : https://prove2.me/theorems/135810ac-4f13-5f9f-a1d0-299c46da8bea
-- title:
--   V2T17_T2Walk
-- statement:
--   T2Walk: kernel-walk constants and conclusions as a typeclass

import Mathlib
import Definitions.hex_fc.hex_d4.Def_V2T16a_SmallG2

/-! The kernel walk conclusions of `SmallG2.lean`, packaged as a typeclass so that the
downstream estimates can be stated without re-deriving the `10⁴`-step computation. -/

namespace TernaryGoldbach.MinorArcs.SmallG2

/-- `D² ∫₁^{10⁴} g₂/y`, computed by the kernel walk. -/
def Ifin : ℤ := 1442305043071741356929337106029717587029646414197648482569251

/-- `D² ∫₁^{10⁴} |g₂|`, computed by the kernel walk. -/
def Jfin : ℕ := 9218553783470309560072038260070108962893361103201224033363762

class T2Walk : Prop where
  hI : Isp XX ≤ Ifin
  hJ : Jsp XX = Jfin
  hk : ∀ k, 16 ≤ k → k < XX → (k < S0 → GoodAB k) ∧ (S0 ≤ k → GoodIJ k)

end TernaryGoldbach.MinorArcs.SmallG2


