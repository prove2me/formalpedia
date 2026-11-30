-- Prove2me | solution 1 for FirstPassageLinearTransport.parityBit_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:14:56.890401+00:00
-- url     : https://prove2.me/submissions/453343eb-4b46-4c8f-a4d4-d49198676d7c

import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
import Definitions.hex_15.hex_c5.Def_FirstPassageLinearTransport_RawDynamics
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_54.hex_ea.Thm_FirstPassageLinearTransport_orbit_add
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero


attribute [local simp] FirstPassageLinearTransport.rawOrbit_zero

set_option autoImplicit true
open FirstPassageLinearTransport
namespace FirstPassageLinearTransport
theorem _root_.solution (n k j : ℕ) :
    parityBit n (k + j) = parityBit (orbit k n) j := by
  apply Fin.ext
  simp [parityBit, Nat.add_comm k j, orbit_add]
end FirstPassageLinearTransport
