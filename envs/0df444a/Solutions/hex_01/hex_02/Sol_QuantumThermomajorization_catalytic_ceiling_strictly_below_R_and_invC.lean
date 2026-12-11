-- Prove2me | solution 1 for QuantumThermomajorization.catalytic_ceiling_strictly_below_R_and_invC
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:26:04.221161+00:00
-- url     : https://prove2.me/submissions/c6227239-de48-4c29-ab5e-74b22f18409f

import Theorems.hex_58.hex_cf.Thm_QuantumThermomajorization_mul_pos_int

open QuantumThermomajorization

theorem solution (rn rd cn cd : Int)
    (hrd : 0 < rd) (hR : rd < rn) (hcn : 0 < cn) (hC : cn < cd) :
    let D := rd * cd + cn * (rn - 2 * rd)
    let N := rn * cd - cn * rd
    -- Strict gap below R = rn/rd: rn*D - rd*N = cn*(rn - rd)^2 > 0
    rn * D - rd * N = cn * ((rn - rd) * (rn - rd)) ∧
    rd * N < rn * D ∧
    -- Strict gap below 1/C_* = cd/cn: cd*D - cn*N = rd*(cd - cn)^2 > 0
    cd * D - cn * N = rd * ((cd - cn) * (cd - cn)) ∧
    cn * N < cd * D := by
  have h1 : 0 < cn * ((rn - rd) * (rn - rd)) := mul_pos_int hcn (mul_pos_int (by omega) (by omega))
  have h2 : 0 < rd * ((cd - cn) * (cd - cn)) := mul_pos_int hrd (mul_pos_int (by omega) (by omega))
  have hid1 : rn * (rd * cd + cn * (rn - 2 * rd)) - rd * (rn * cd - cn * rd)
      = cn * ((rn - rd) * (rn - rd)) := by grind
  have hid2 : cd * (rd * cd + cn * (rn - 2 * rd)) - cn * (rn * cd - cn * rd)
      = rd * ((cd - cn) * (cd - cn)) := by grind
  exact ⟨hid1, by omega, hid2, by omega⟩
