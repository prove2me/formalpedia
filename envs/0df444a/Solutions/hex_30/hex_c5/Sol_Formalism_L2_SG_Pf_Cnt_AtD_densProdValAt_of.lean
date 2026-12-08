-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.AtD.densProdValAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:38:15.68008+00:00
-- url     : https://prove2.me/submissions/b8d19dce-b584-4653-9942-c41e9b2ab28e

import Mathlib
import Definitions.hex_3d.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_Assemble
import Definitions.hex_f4.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalFormIntegralOnLattice
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AbsNormSmallFinite
import Definitions.hex_d3.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensJordanL
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_b4.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_TotallyPositiveAll
import Definitions.hex_9f.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsometryFixFlagAnisotropicVectorOfFixFrame
import Definitions.hex_c7.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanDecompositionExists
import Definitions.hex_37.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalUnimodularHolds
import Definitions.hex_6a.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsHolds
import Definitions.hex_80.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GluingMassHolds
import Definitions.hex_6d.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_05.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PerpendicularDefinitionHolds
import Definitions.hex_43.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormulaExplicitAtOfEta
import Theorems.hex_e3.hex_79.Thm_Formalism_HermitianLattices_Ext_L3_alphaStd_pos
import Theorems.hex_c1.hex_fc.Thm_Formalism_L2_SG_Pf_Cnt_field_dictionary_holds
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_SG_Pf_NcArithG_rm_eq
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_9a.hex_c9.Thm_P2M_Formalism_L2_SG_Pf_Cnt_alpha_split__e8c013b11e82
import Theorems.hex_37.hex_92.Thm_PI_UnitaryGroupMassFormula_CntFormula_residue_field_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.AtD
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Cnt.AtD
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hη : EtaLocAt D) : DensProdValAt D := by
  intro δ M _ p c hc
  obtain ⟨hK, hF, -⟩ := field_dictionary_holds D
  have hm := Formalism.L2.SG.Pf.NcArithG.rm_eq D
  have hk5 : D.R.m + 3 ≤ D.R.k := D.R.m_add_three_le_k
  have hr : D.R.r = D.R.k + D.R.m - 1 := rfl
  have hq := PI.UnitaryGroupMassFormula.CntFormula.residue_field_card D p
  have hmax : p.asIdeal.IsMaximal := p.isMaximal
  have hpos := alphaStd_pos hK hF hmax (D.R.k - 1 - c)
  rw [eq_div_iff hpos.ne', alpha_split' (K := D.host.E) p.asIdeal (show D.R.k - 1 - c ≤ D.R.r by omega), mul_comm]
  congr 1
  unfold Formalism.L2.SG.DensExact.densProd
  rw [hq, hη p, show D.R.r + 1 - (2 * (D.R.rS + 1) + c) = D.R.k - 1 - c + 1 by omega]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [zpow_neg, zpow_natCast]
end Formalism.L2.SG.Pf.Cnt.AtD
