-- Prove2me | solution 1 for Q812Fr2.toNat_add_ofNat_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:22.369081+00:00
-- url     : https://prove2.me/submissions/cf017c24-e6d6-4c2c-947c-80dd521d7d2d

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

section
-- module Solutions.Q837L.Q812.Frame2
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem toNat_add_ofNat_q837l_oai (G : BitVec 64) (x : Nat) (h : G.toNat + x < 2 ^ 64) :
    (G + BitVec.ofNat 64 x).toNat = G.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  rw [this]; exact Nat.mod_eq_of_lt h

/-! ## Geometry of groups -/


/-! ## User blocks -/


/-! ## Memory transfer -/

/-! ## Groups in memory -/


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2
end

theorem solution : type_of% @Q812Fr2.toNat_add_ofNat_q837l_oai := @Q812Fr2.toNat_add_ofNat_q837l_oai
