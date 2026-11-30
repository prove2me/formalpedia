-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.db_rk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:38:08.376344+00:00
-- url     : https://prove2.me/submissions/41d3caf2-979a-490c-b26a-24cf52bd3960

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL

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
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution (D : D7) : (3 : ℝ) ≤ D.R.k ∧ (2 : ℝ) ≤ D.R.m ∧ (D.R.k : ℝ) ≤ D.R.t ∧ (D.R.k : ℝ) ≤ D.R.r ∧
    (1 : ℝ) ≤ D.R.n ∧ (D.R.f : ℝ) = 2 * D.R.n ∧ (D.R.m : ℝ) ≤ D.R.k := by
  have h1 := D.R.m_add_three_le_k
  have h2 := D.R.two_le_m
  have h3 := D.R.rank_add_five_le
  have hn : 1 ≤ D.R.n := D.R.toFrame.ord_pos
  refine ⟨by exact_mod_cast (by omega : 3 ≤ D.R.k), by exact_mod_cast h2,
    by exact_mod_cast (by omega : D.R.k ≤ D.R.t), ?_, by exact_mod_cast hn, ?_,
    by exact_mod_cast (by omega : D.R.m ≤ D.R.k)⟩
  · have : D.R.k ≤ D.R.r := by unfold Ranks.r; omega
    exact_mod_cast this
  · unfold Ranks.f; push_cast; ring
end Formalism.MainNotions.GlobalTheoryTheory.JDB
