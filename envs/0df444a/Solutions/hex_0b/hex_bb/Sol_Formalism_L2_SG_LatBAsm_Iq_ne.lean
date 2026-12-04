-- Prove2me | solution 1 for Formalism.L2.SG.LatBAsm.Iq_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:13:41.483882+00:00
-- url     : https://prove2.me/submissions/4c036abd-ff0b-4911-a1a9-bf614f3535d2

import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_dd.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FinrankLeOfMapLe
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_d3.hex_4b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateWords
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Theorems.hex_74.hex_c3.Thm_Formalism_L2_SG_LatBAsm_ddPow_eq
import Theorems.hex_16.hex_d1.Thm_Formalism_L2_SG_LatBAsm_qdPow_eq
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_0f.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gS_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
namespace Formalism.L2.SG.LatBAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Places
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Places
section Self
variable {D : D7}
private theorem ddPow_ne_zero (h : ℕ) : ddPow D h ≠ 0 := by
  rw [ddPow_eq]
  exact inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr (Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI_ne_bot h))
end Self
section Norms
variable {D : D7}
variable (w : Point D.host.E (D.R.rS + 1))
end Norms
section Const
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (w : Point D.host.E (D.R.rS + 1))
end Const
section Main
end Main
end Formalism.L2.SG.LatBAsm
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LatBAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (w : Point D.host.E (D.R.rS + 1))
namespace Formalism.L2.SG.LatBAsm
theorem _root_.solution (q : Formalism.L2.SG.RealObj.FreeE w) : Iq w q ≠ 0 := by
  have hg : ((Formalism.MainNotions.S.Lat.gS D : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.mpr (Formalism.MainNotions.LocalModelPeriodLattices.gS_pos D).ne'
  unfold Iq
  split_ifs
  · exact ddPow_ne_zero _
  · rw [qdPow_eq]
    exact mul_ne_zero (ddPow_ne_zero _) (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hg)
end Formalism.L2.SG.LatBAsm
