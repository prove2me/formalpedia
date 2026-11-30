-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.jnt_duS_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:55:50.586803+00:00
-- url     : https://prove2.me/submissions/90718e96-facd-412a-a886-ae86fab6b772

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution (D : D7) (Lv : LevelData D) (u : D.what₂.Word) (h4f : StandardLattice.Conclusion4f D Lv)
    (hg : StandardLattice.GBig D) (hs : ∀ i, StandardLattice.SplitsF D (D.host.g i)) (hsT : StandardLattice.SplitsF D (D.mem u).A.T)
    (hM : StandardLattice.Mu0Tie D u) (hDu : StandardLattice.FactDuStar D) (hT : 2 < (D.mem u).A.T) : 0 < D.duS u := by
  have h := h4f hg hs u hsT hM
  have h1 : (0 : ℝ) < StandardLattice.duStarU D u := by
    rw [← hDu u]
    exact_mod_cast (D.mem u).A.duStar_pos
  have hT' : (1 : ℝ) < ((D.mem u).A.T : ℝ) := by exact_mod_cast (by omega : 1 < (D.mem u).A.T)
  have hk : D.R.k ≠ 0 := by
    have := D.R.m_add_three_le_k
    omega
  have h2 : (0 : ℝ) < ((D.mem u).A.T : ℝ) ^ D.R.k - 1 := by
    have := one_lt_pow₀ hT' hk
    linarith
  have h3 : (0 : ℝ) < ((D.duS u : ℕ) : ℝ) := by
    show (0 : ℝ) < ((haveI := (D.mem u).A.Mu0_fd; Module.finrank ℂ (D.mem u).A.Mu0 : ℕ) : ℝ)
    rw [h]
    positivity
  exact_mod_cast h3
end Formalism.MainNotions.GlobalTheoryTheory
