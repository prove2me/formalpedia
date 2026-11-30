-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.UpperTriangularReduction.red_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:10:20.424134+00:00
-- url     : https://prove2.me/submissions/80a62378-0953-4de1-afac-9cc52e3beefa

import Mathlib
import Definitions.hex_fb.hex_50.Def_Formalism_SharpRestriction_GlobalSchurBounds_ConclusionR7abs
import Definitions.hex_b5.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_BranchingInterlacingPairs
import Definitions.hex_e3.hex_8e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PairwiseIndependenceComplementHolds
import Theorems.hex_54.hex_6d.Thm_Formalism_MainNotions_UnusedSlot33_UpperTriangularReduction_UT_nilp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.MainNotions.UnusedSlot33.UpperTriangularReduction
open Matrix Filter Topology Polynomial
variable (g k : ℕ) [Fact g.Prime]
namespace Formalism.MainNotions.UnusedSlot33.UpperTriangularReduction
theorem _root_.solution {B : Matrix (Fin k) (Fin k) (ZMod g)} (hB : UT B) : B ^ g ^ k = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Subsingleton.elim _ _
  · have : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk
    have : CharP (Matrix (Fin k) (Fin k) (ZMod g)) g := Matrix.charP g
    have h1 : (B - 1) ^ g ^ k = B ^ g ^ k - 1 ^ g ^ k :=
      sub_pow_char_pow_of_commute g k (Commute.one_right B)
    have h2 : (B - 1) ^ g ^ k = 0 :=
      pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : g.Prime).one_lt).le hB.nilp
    rw [h2, one_pow] at h1
    exact (sub_eq_zero.1 h1.symm)
end Formalism.MainNotions.UnusedSlot33.UpperTriangularReduction
