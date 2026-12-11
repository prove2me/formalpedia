-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.u2_two_atom_isotropy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:14:26.969775+00:00
-- url     : https://prove2.me/submissions/3c395203-6a6d-43e9-8b02-366fe9053799

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    let vp : GInt × GInt := (GInt.one, GInt.imUnit)
    let vm : GInt × GInt := (GInt.one, GInt.neg GInt.imUnit)
    -- Off-diagonal entry of v_+ v_+^* + v_- v_-^* is 0, diagonal entries are 2:
    vp.1 * vp.2.conj + vm.1 * vm.2.conj = GInt.zero ∧
    vp.1 * vp.1.conj + vm.1 * vm.1.conj = ⟨2, 0⟩ ∧
    vp.2 * vp.2.conj + vm.2 * vm.2.conj = ⟨2, 0⟩ := by
  decide
