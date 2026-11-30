-- Prove2me | solution 1 for QseriesFormalization.Ch10.exists_splitPrimeCert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:00:29.632585+00:00
-- url     : https://prove2.me/submissions/a9862ac5-72bb-4237-8525-f6c9516b17f7

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Theorems.hex_4d.hex_b5.Thm_QseriesFormalization_Ch10_exists_splitPrimeGenerator

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution {p : Nat}
    (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    Nonempty (SplitPrimeCert p) := by
  rcases exists_splitPrimeGenerator hp hp10 with ⟨π, hnorm⟩
  exact ⟨SplitPrimeCert.ofGenerator p π hp hp10 hnorm⟩
end QseriesFormalization.Ch10
