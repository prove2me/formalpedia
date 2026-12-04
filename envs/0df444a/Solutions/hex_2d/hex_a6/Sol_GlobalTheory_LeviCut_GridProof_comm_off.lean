-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.comm_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:20:57.418287+00:00
-- url     : https://prove2.me/submissions/06513e34-ed0a-48c2-9ac4-f2921d192a37

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution (hD : GlRel N D) {a b c d : ℕ} (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (hbc : b ≠ c) (hda : d ≠ a) : Commute (D a b) (D c d) := by
  have := hD a b c d ha hb hc hd
  rw [if_neg hbc, if_neg hda, sub_zero] at this
  exact sub_eq_zero.mp this
end GlobalTheory.LeviCut.GridProof
