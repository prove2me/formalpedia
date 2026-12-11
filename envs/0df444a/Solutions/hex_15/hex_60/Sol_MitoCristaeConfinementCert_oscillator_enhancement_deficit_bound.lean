-- Prove2me | solution 1 for MitoCristaeConfinementCert.oscillator_enhancement_deficit_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:36:39.712683+00:00
-- url     : https://prove2.me/submissions/a0b0fc7d-eba4-40e5-9556-b8a33fbca05f

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (Fenh f_bulk f_req f_max : Int)
    (hFpos : 0 <= Fenh) (hfle : f_bulk <= f_max) (hReq : f_req <= Fenh * f_bulk) :
    f_req <= Fenh * f_max /\
    (25 * 6390784 * 1000 > 4187 * 38155329 /\
     100 * 6390784 * 1000 > 16749 * 38155329 /\
     6 * 100 * 6390784 > 100 * 38155329) := by
  have h1 : Fenh * f_bulk <= Fenh * f_max := Int.mul_le_mul_of_nonneg_left hfle hFpos
  exact ⟨by omega, ⟨by decide, by decide, by decide⟩⟩
