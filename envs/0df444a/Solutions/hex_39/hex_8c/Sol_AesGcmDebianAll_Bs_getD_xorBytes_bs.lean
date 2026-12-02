-- Prove2me | solution 1 for AesGcmDebianAll.Bs.getD_xorBytes_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:35.021781+00:00
-- url     : https://prove2.me/submissions/43470b2b-a3a2-420e-8d8f-2dc76756f772

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathBits
/-! # Bit-level behaviour of the vector operations of `Defs.lean` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## `vtbl` -/

/-! ## `vext`, `vushr`, `vshl`, `rep8` -/

/-! ## `vOfBytes`, `rv32`, `vcmtst`, `leBytes` -/

/-! ## Byte lists -/

theorem getD_xorBytes_bs_oai (a b : List (BitVec 8)) (i : Nat) (ha : i < a.length) (hb : i < b.length) :
    (xorBytes a b).getD i 0 = a.getD i 0 ^^^ b.getD i 0 := by
  unfold xorBytes
  simp [List.getD_eq_getElem?_getD, ha, hb]

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.getD_xorBytes_bs_oai := @AesGcmDebianAll.Bs.getD_xorBytes_bs_oai
