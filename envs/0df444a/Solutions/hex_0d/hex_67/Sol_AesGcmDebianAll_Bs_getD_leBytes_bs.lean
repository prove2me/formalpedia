-- Prove2me | solution 1 for AesGcmDebianAll.Bs.getD_leBytes_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:34.092746+00:00
-- url     : https://prove2.me/submissions/fb2c5586-36f5-489f-bb62-1b1804b6e0ee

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

theorem getD_leBytes_bs_oai (v : BitVec 128) (q : Nat) (hq : q < 16) :
    (leBytes 16 v).getD q 0 = v.extractLsb' (8 * q) 8 := by
  unfold leBytes
  rw [List.getD_eq_getElem?_getD]
  simp [hq]

/-! ## Byte lists -/

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.getD_leBytes_bs_oai := @AesGcmDebianAll.Bs.getD_leBytes_bs_oai
