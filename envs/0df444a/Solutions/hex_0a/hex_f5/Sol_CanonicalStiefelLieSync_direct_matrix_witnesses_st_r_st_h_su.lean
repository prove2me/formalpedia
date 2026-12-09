-- Prove2me | solution 1 for CanonicalStiefelLieSync.direct_matrix_witnesses_st_r_st_h_su
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:25:32.05715+00:00
-- url     : https://prove2.me/submissions/91a78f96-d603-406e-8ffe-c5bbafcf7300

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution :
    stR24_direct_witness = (16000, 5000) ∧
    sp1_direct_witness = (36000, 7500) ∧
    -- Verify exact match with formulas:
    -- St_R(2,4): 16000 / 3125 = 128/25 = 2*(8/5)^2; 5000 / 625 = 8 = 2*(4+2-2)
    (16000 * 25 = 128 * 3125) ∧ (5000 = 8 * 625) ∧
    -- Sp(1): 36000 / 3125 = 288/25 = 8*(4/5) + 8*(4/5)^2; 7500 / 625 = 12 = 4*1*(1+1+1)
    (36000 * 25 = 288 * 3125) ∧ (7500 = 12 * 625) ∧
    -- SU(4) center i*I_4: C=0, S=4, Re tr(M^2)=-4 -> 16*T = 16*(16-16) + (0+0-8*(-4)-32) = 0
    (16 * (16 - 16) + (0 + 0 - 8 * (-4) - 32) = (0 : Int)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
