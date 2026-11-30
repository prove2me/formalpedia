-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.gBig_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:52:18.882735+00:00
-- url     : https://prove2.me/submissions/c7041d5a-c1d5-40b0-87aa-602ce025dffe

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3d.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_rk
import Theorems.hex_af.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_basic
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 3 ≤ L.sc.x) : StandardLattice.GBig D := by
  obtain ⟨hk3, hm2, hkt, hkr, hn1, hf, hmk⟩ := db_rk D
  obtain ⟨hL1, hLx, hb2, hkb, hvb, hlx⟩ := db_basic L S hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hG, -⟩ := S
  refine ⟨0, ?_⟩
  have hg : ((D.R.k : ℝ) * L.sc.b) ^ 8 ≤ (D.host.g 0 : ℝ) := (hG 0 0).1
  have hfk : (D.R.f : ℝ) ≤ D.R.k := by
    have : D.R.f ≤ D.R.k := by unfold Ranks.f Ranks.n; exact D.R.f_le_k
    exact_mod_cast this
  have hkb1 : 1 ≤ (D.R.k : ℝ) * L.sc.b := by nlinarith
  have h28 : ((D.R.k : ℝ) * L.sc.b) ^ 2 ≤ ((D.R.k : ℝ) * L.sc.b) ^ 8 := pow_le_pow_right₀ hkb1 (by norm_num)
  have h2k : 2 * (D.R.k : ℝ) ≤ (D.R.k : ℝ) * L.sc.b := by nlinarith
  have h4 : (2 * (D.R.k : ℝ)) ^ 2 ≤ ((D.R.k : ℝ) * L.sc.b) ^ 2 := pow_le_pow_left₀ (by linarith) h2k 2
  have h1 : (2 : ℝ) * D.R.f * D.R.k + 1 < (D.host.g 0 : ℝ) := by nlinarith
  have h2 : 2 * D.R.f * D.R.k + 1 < D.host.g 0 := by exact_mod_cast h1
  omega
end Formalism.MainNotions.GlobalTheoryTheory.JDB
