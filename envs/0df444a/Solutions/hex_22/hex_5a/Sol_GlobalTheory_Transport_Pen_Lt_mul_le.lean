-- Prove2me | solution 1 for GlobalTheory.Transport.Pen.Lt.mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T13:52:52.075548+00:00
-- url     : https://prove2.me/submissions/511a7bdb-4dff-4a60-bc11-81231beee239

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Pen
open Matrix
variable {k Γ : Type} [Field k] [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) {a b c : ℕ}
variable {v}
namespace GlobalTheory.Transport.Pen
namespace Lt
theorem _root_.solution {A : Matrix (Fin a) (Fin b) k} {B : Matrix (Fin b) (Fin c) k} (h : Lt v A) (h' : Le v B) : Lt v (A * B) :=
  fun i j => by
    rw [Matrix.mul_apply]
    exact Valuation.map_sum_lt _ one_ne_zero fun l _ => by
      rw [map_mul]; exact (mul_le_of_le_one_right' (h' l j)).trans_lt (h i l)
end Lt
end GlobalTheory.Transport.Pen
