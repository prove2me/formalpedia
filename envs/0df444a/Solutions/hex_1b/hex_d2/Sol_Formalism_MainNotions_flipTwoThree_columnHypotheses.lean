-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.columnHypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:43:12.155095+00:00
-- url     : https://prove2.me/submissions/059496e8-baeb-4556-b8e7-54093f07fb3d

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_29.hex_46.Thm_Formalism_MainNotions_flipTwoThree_finrank_cmField_eq_two_mul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3c.hex_d5.Thm_Formalism_BasicNotions_D7_X_form_pos
import Theorems.hex_41.hex_07.Thm_Formalism_BasicNotions_Spaces_X_form_pos
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e1.hex_2d.Thm_Formalism_MainNotions_flipTwoThree_b_Tu_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module NumberField Formalism.BasicNotions IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) :
    ColHyp D.what₂.places (D.sp.X 0) D.R.f (D.R.N 0) (Tu D u) (D.clsLat u 0) where
  tc := inferInstance
  tcE := D.sp.cm.cmUnram.1
  pl := ⟨D.plEq, D.val_eq⟩
  deg := finrank_cmField_eq_two_mul D
  rank := D.sp.X_rank 0 (Nat.zero_le _)
  npos := rank_zero_pos D
  Tpos := by exact_mod_cast b_Tu_pos D u
  conj := D.sp.cm.cmUnram.2.1
  pos := fun τ x hx => D.X_form_pos 0 (Nat.zero_le _) τ x hx
  lat := D.clsLat_lat u 0
end Formalism.MainNotions.flipTwoThree
