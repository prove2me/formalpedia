-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.ptOfList_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:47:43.299718+00:00
-- url     : https://prove2.me/submissions/418e7a0a-5b22-43f0-becc-bc89a85f50cd

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Theorems.hex_a5.hex_0a.Thm_Formalism_L2_SG_Pf_LMK_signPt_join
import Theorems.hex_c4.hex_c7.Thm_Formalism_L2_SG_Pf_LMK_isPtL_append
import Theorems.hex_2e.hex_22.Thm_Formalism_L2_SG_Pf_LMK_ptOfList_some
import Theorems.hex_2b.hex_c8.Thm_Formalism_L2_SG_Pf_LMK_ptOfList_of
import Theorems.hex_44.hex_29.Thm_Formalism_L2_SG_DataInst_sign_list_fst
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution {m s : ℕ} {h : TB.Pt D.host.E} (hl : TB.level h = m) {w : Point D.host.E m}
    (hw : ptOfList m h = some w) (hs : 1 ≤ s) {t : D.host.E} (ht : t ≠ 0) :
    ∃ W : Point D.host.E (m + s), ptOfList (m + s) (TB.join h s t) = some W ∧
      W.1 = w.1 ++ [(sgn D (m + s) * t, s)] := by
  obtain ⟨hp, hw1⟩ := ptOfList_some hw
  have hfst : ((signPt D.R.rS h).map Prod.fst).sum = m := by
    unfold signPt; rw [sign_list_fst]; exact hl
  have hsg : sgn D (m + s) * t ≠ 0 := mul_ne_zero (sgn_ne _) ht
  have e1 : D.R.rS + 1 - (1 + TB.level h + s - 1) = D.R.rS + 1 - (m + s) := by rw [hl]; congr 1; omega
  have hP : Formalism.L2.S.IsPtL (signPt D.R.rS (TB.join h s t)) (m + s) := by
    rw [signPt_join, e1]
    exact (isPtL_append _ s _ m hfst).2 ⟨hp, hs, hsg⟩
  obtain ⟨W, hW, hW1⟩ := ptOfList_of hP
  refine ⟨W, hW, ?_⟩
  rw [hW1, signPt_join, e1, List.map_append, ← hw1]
  rfl
end Formalism.L2.SG.Pf.LMK
