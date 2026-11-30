-- Prove2me | solution 2 for bp_no_frey_package
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T11:19:03.564062+00:00
-- url     : https://prove2.me/submissions/0bbf1820-4d0e-4dfc-8487-fca6540ca9d8

import Theorems.hex_cf.hex_00.Thm_fermat_last_theorem
import Definitions.hex_5f.hex_39.Def_bp_FreyPackage
import Mathlib.NumberTheory.FLT.Basic

theorem solution (P : FreyPackage) : False := by
  -- Fermat's Last Theorem for the exponent `P.p ≥ 5`, over ℕ, from the proved theorem.
  have hnat : FermatLastTheoremWith ℕ P.p := by
    intro a b c ha hb hc
    exact fermat_last_theorem P.p (by have := P.hp5; omega) a b c
      (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc)
  -- Transfer to nonzero integers.
  have hint : FermatLastTheoremWith ℤ P.p :=
    fermatLastTheoremFor_iff_int.mp (fermatLastTheoremFor_iff_nat.mpr hnat)
  exact hint P.a P.b P.c P.ha0 P.hb0 P.hc0 P.hFLT
