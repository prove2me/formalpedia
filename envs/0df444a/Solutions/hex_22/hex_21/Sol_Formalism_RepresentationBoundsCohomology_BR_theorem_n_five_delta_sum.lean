-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.theorem_n_five_delta_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:23:47.826837+00:00
-- url     : https://prove2.me/submissions/d9babb8d-8ea3-4dde-8b59-274ac46736b8

import Definitions.hex_5f.hex_5c.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_WachTwistTheoremDeltaClause
import Definitions.hex_5f.hex_33.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveTopHolds
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG IsDiscreteValuationRing
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : WachTwistTheoremDeltaSum := by
  intro ℓ hℓ s₀ t
  have : Fact ℓ.Prime := ⟨hℓ⟩
  induction t with
  | zero =>
    rw [show Finset.Ioo 0 (0 + 1) = ∅ from by
      ext i; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega]
    simp
  | succ t ih =>
    have h : Finset.Ioo 0 (t + 1 + 1) = insert (t + 1) (Finset.Ioo 0 (t + 1)) := by
      ext i; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [h, Finset.sum_insert (by simp), ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero t) (Nat.factorial_ne_zero t)]
    ring
end Formalism.RepresentationBoundsCohomology.BR
