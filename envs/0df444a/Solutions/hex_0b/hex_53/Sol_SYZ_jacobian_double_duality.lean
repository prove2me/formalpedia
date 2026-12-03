-- Prove2me | solution 1 for SYZ.jacobian_double_duality
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:01:13.99632+00:00
-- url     : https://prove2.me/submissions/3440e187-1172-4091-906d-569be0f2cf44

import Definitions.hex_0d.hex_4c.Def_SYZ

set_option autoImplicit false

theorem solution (r : ℕ) :
    Nonempty (SYZ.Fibre r ≃ₗ[ℤ] SYZ.DoubleDual r) := by
  exact ⟨(SYZ.charEquiv r).symm.trans ((SYZ.charEquiv r).dualMap)⟩
