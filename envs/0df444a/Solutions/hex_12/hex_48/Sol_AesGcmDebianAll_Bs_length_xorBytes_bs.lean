-- Prove2me | solution 1 for AesGcmDebianAll.Bs.length_xorBytes_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:36.699265+00:00
-- url     : https://prove2.me/submissions/3fa5bec1-28b5-497a-a987-c4096a385493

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

theorem length_xorBytes_bs_oai (a b : List (BitVec 8)) :
    (xorBytes a b).length = min a.length b.length := by
  simp [xorBytes]

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.length_xorBytes_bs_oai := @AesGcmDebianAll.Bs.length_xorBytes_bs_oai
