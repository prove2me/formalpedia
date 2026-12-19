-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.CloudRec.evG_scaleOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:34:44.832008+00:00
-- url     : https://prove2.me/submissions/b1b84f9e-cb27-4709-9aa5-0797548df8fc

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_6f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MtOfFactors
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
import Definitions.hex_b0.hex_fc.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EntPlNonempty
import Definitions.hex_e4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoicesKernelDatumAdaptedBasesStatement
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeLayerTrueColumnsParametersFreeStatement
import Definitions.hex_a3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsKernelDataAtServedPlaceStatement
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparisonStatement
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScaleStatement
import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_WLeWjOne
import Definitions.hex_4f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnChoiceCloudBoundLeExplicit
import Theorems.hex_7c.hex_e2.Thm_GlobalTheory_Mem_Top_Bl_CloudRec_scaleOK_large
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_24.hex_de.Thm_Formalism_MainNotions_G_ChF_FamTies_H
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_f8.hex_fd.Thm_Formalism_MainNotions_G_Joints_F6_c2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_47.Thm_GlobalTheory_Mem_Top_evG_good
import Theorems.hex_0c.hex_ba.Thm_PI_KLW_NO_eps
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Df NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.CloudRec
namespace GlobalTheory.Mem.Top.Bl.CloudRec
theorem _root_.solution : EvG ScaleOK := by
  obtain ⟨ε0, hε0, H⟩ := evG_good
  refine ⟨ε0, hε0, fun eps C8 C5 c6 Cb he h1 h2 h3 => ?_⟩
  obtain ⟨K0, HK⟩ := H eps C8 C5 c6 Cb he h1 h2 h3
  refine ⟨K0, fun C hC h4 h5 => ?_⟩
  obtain ⟨c1, H1⟩ := HK C hC h4 h5
  refine ⟨max c1 0, fun cD hcD => ?_⟩
  obtain ⟨c2, H2⟩ := H1 cD (le_trans (le_max_left _ _) hcD)
  refine ⟨c2, fun ch hch => ?_⟩
  obtain ⟨x0, -⟩ := H2 ch hch
  obtain ⟨x1, hx1⟩ := scaleOK_large eps he h2 cD (le_trans (le_max_right _ _) hcD)
  exact ⟨max x0 x1, fun K _ e2 _ e4 e5 _ => hx1 K e4 e2 (le_trans (le_max_right _ _) e5)⟩
end GlobalTheory.Mem.Top.Bl.CloudRec
