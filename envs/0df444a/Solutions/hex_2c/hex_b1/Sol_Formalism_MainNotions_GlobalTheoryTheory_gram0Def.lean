-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.gram0Def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:09:32.325726+00:00
-- url     : https://prove2.me/submissions/f1b32506-9c82-4dcd-82e9-63e0a7b7329b

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_bc.hex_00.Thm_Formalism_MainNotions_GlobalTheoryTheory_JGD_sig_reindex
import Theorems.hex_a3.hex_22.Thm_Formalism_MainNotions_GlobalTheoryTheory_JGD_isDef_of_sig
import Theorems.hex_a9.hex_4d.Thm_Formalism_BasicNotions_Spaces_baseGram_isHermitian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JGD
open Matrix NumberField
namespace Formalism.MainNotions.GlobalTheoryTheory.JGD
namespace _root_.Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (D : D7) : Gram0Def D := by
  letI := D.host.cmStar
  haveI : FiniteDimensional D.host.F D.host.E :=
    Module.finite_of_finrank_pos (by rw [D.sp.cm.deg2]; norm_num)
  refine isDef_of_sig D.sp.cm.sig D.sp.gram0 D.sp.baseGram_isHermitian ?_ ?_ ?_ ?_
  · intro a ha
    exact (D.sp.cm.fixed a).mp ha
  · intro a
    exact star_star a
  · intro τ a
    exact D.sp.cm.cmUnram.2.1 τ a
  · intro τ
    have hs := D.sp.X_sig 0 τ
    have hmap : D.sp.gram0.map τ =
        ((D.sp.X 0).gram.map τ).reindex (finCongr D.sp.rank0) (finCongr D.sp.rank0) := by
      ext i j; rfl
    rw [hmap]
    rcases D.sp.X_def 0 (Nat.zero_le _) τ with h | h
    · left
      rw [h] at hs
      exact sig_reindex _ _ D.sp.rank0 rfl hs
    · right
      rw [h] at hs
      exact sig_reindex _ _ rfl D.sp.rank0 hs
end _root_.Formalism.MainNotions.GlobalTheoryTheory
end Formalism.MainNotions.GlobalTheoryTheory.JGD
