-- Prove2me | solution 1 for V7.abovePhaseTwoTerminalGradientBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:01:10.65626+00:00
-- url     : https://prove2.me/submissions/8bc6c94b-cece-4bc0-8da3-ca635ec98d48

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
import Theorems.hex_e4.hex_5c.Thm_V7_Stage4AboveTwoDualPhase_phaseTwoHorizonBound

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution (p : ℝ) (hp : 2 < p)
    (delta : ℝ) (hdelta : 0 < delta)
    (n : ℕ)
    (hn : n = Nat.ceil ((aboveJp p / delta) ^ (p / (p + 2))))
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data)
    (hgap0 : data.oracle.value (data.q 0) -
      sInf (Set.range data.oracle.value) ≤ delta)
    (hu : data.u = Stage4AboveTwoDualPhase.plateauU p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n)
    (hdw : data.dw = Stage4AboveTwoDualPhase.plateauDw p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
        delta ^ (conjugateExponent p) / conjugateExponent p ∧
      lpNorm (conjugateExponent p)
        (data.oracle.gradient (data.q n)) ≤ delta :=
  Stage4AboveTwoDualPhase.phaseTwoHorizonBound p hp delta hdelta n hn
    data hass hgap0 hu hdw
end V7
