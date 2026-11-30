-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.muRank_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:58.736573+00:00
-- url     : https://prove2.me/submissions/74593617-001e-4874-86db-dd2c20475bc2

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_4a.hex_1f.Thm_Formalism_MainNotions_GlobalTheoryTheory_jnt_rank_pos
import Theorems.hex_83.hex_5b.Thm_Formalism_MainNotions_StandardLattice_factDuStar_fam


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
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (crystallineComparison C3 : ℝ) (hN : NuFullF Fm)
    (h10 : product_first_zeroth_parts.ConclusionOnFamily Fm crystallineComparison) (hS : SettingEventually Fm) (h24 : StandardLattice.FamilyPartFour Fm C3) (hR : RankCondF Fm) :
    J.MuRank Fm := by
  obtain ⟨a0, hN⟩ := hN
  obtain ⟨a1, h10⟩ := h10
  obtain ⟨a2, hS⟩ := hS
  obtain ⟨a3, hR⟩ := hR
  refine ⟨max (max a0 a1) (max (max a2 a3) (Fm.x1 + 1)), fun x hx i u => ?_⟩
  have b0 : a0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have b1 : a1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have b2 : a2 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have b3 : a3 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have b4 : Fm.x1 < x := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    linarith
  obtain ⟨hg, hs, hu⟩ := hR x b3 b4 i
  have hSet := hS x b2 b4 i u
  exact jnt_rank_pos (Fm.D x i) (Fm.ex x b4 i).lev u (hN x b0 i) hSet (h10 x b1 i u hSet).2.1
    (h24 x b4 i).2.2.2.2.2.2.2.1 hg hs (hu u).1 (hu u).2 (StandardLattice.factDuStar_fam Fm x b4 i)
end Formalism.MainNotions.GlobalTheoryTheory
