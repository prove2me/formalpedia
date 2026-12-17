-- Prove2me | Definitions.hex_c7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyLiftExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyLiftExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:27:58.701741+00:00
-- url     : https://prove2.me/theorems/c71c69ac-269d-58de-8c12-03d4a2fedda5
-- title:
--   Flag Variety Lift Exists
-- statement:
--   Definitions and structural lemmas for Flag Variety Lift Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietyLiftExists.lean

import Mathlib
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagUniversalStatement
import Definitions.hex_9c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalSubbundleRankStatement
import Definitions.hex_7c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoInclLastStatement
import Definitions.hex_0a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackFlagSectionsFrame
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_24.hex_7e.Thm_GlobalTheory_FlagZ_Univ_step_incl
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_be.hex_8f.Thm_GlobalTheory_T_tautological_subbundle_rank
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_35.hex_89.Thm_P2M_GlobalTheory_T_isIso_incl_last__c01e891625d5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule)
noncomputable section
namespace GlobalTheory.FlagZ.Univ
def univFlag (ι : Type) [Fintype ι] (N : ℕ) (τ : ι) :
    Vert.Flag ((Scheme.Modules.pullback (flStr ι N)).obj (GlobalTheory.FlagZ.Taut.stdE N)) N where
  F := F ι N τ
  ι := incl ι N τ
  isSubbundle i := (GlobalTheory.T.tautological_subbundle_rank ι N τ i).2
  isVB i := (GlobalTheory.T.tautological_subbundle_rank ι N τ i).1
  step := step ι N τ
  step_ι := step_incl ι N τ
  isIso_last := GlobalTheory.T.isIso_incl_last' ι N τ
end GlobalTheory.FlagZ.Univ


