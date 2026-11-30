-- Prove2me | solution 1 for GaussianParity.pi_even_ideal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T08:44:21.497676+00:00
-- url     : https://prove2.me/submissions/32778b66-105f-41c4-9f9b-dfd7377a8af1

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Theorems.hex_9d.hex_13.Thm_GaussianParity_repeatPi_even
import Theorems.hex_c8.hex_ff.Thm_GaussianParity_repeatI_cancel
import Theorems.hex_1a.hex_c6.Thm_GaussianParity_SameValue_symm
import Theorems.hex_fc.hex_7e.Thm_GaussianParity_SameValue_trans


set_option autoImplicit true
open GaussianParity
namespace GaussianParity
theorem _root_.solution (q : Nat) (z : GInt) :
    PiPowerDivisible (2*q) z ↔ BinaryDivisible q z := by
  constructor
  · intro ⟨w, hw⟩
    exact ⟨repeatI q w, (repeatPi_even q w).symm.trans hw⟩
  · intro ⟨w, hw⟩
    refine ⟨repeatNegI q w, ?_⟩
    rw [repeatPi_even, repeatI_cancel]
    exact hw
end GaussianParity
