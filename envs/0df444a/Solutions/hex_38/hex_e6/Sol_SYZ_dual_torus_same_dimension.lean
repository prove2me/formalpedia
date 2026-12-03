-- Prove2me | solution 1 for SYZ.dual_torus_same_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:00:45.33468+00:00
-- url     : https://prove2.me/submissions/ccea2589-bf48-4b0b-a25c-94aa0f829f3c

import Definitions.hex_0d.hex_4c.Def_SYZ

set_option autoImplicit false

theorem solution (r : ℕ) :
    Nonempty (SYZ.CharLattice r ≃ₗ[ℤ] SYZ.Fibre r) := by
  exact ⟨SYZ.charEquiv r⟩
