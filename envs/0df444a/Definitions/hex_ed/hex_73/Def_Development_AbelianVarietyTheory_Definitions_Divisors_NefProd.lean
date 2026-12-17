-- Prove2me | Definitions.hex_ed.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefProd
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_NefProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:15:13.511037+00:00
-- url     : https://prove2.me/theorems/ed73ab46-2335-5e1d-8ed0-13331b998e96
-- title:
--   Nef Prod
-- statement:
--   Definitions and structural lemmas for Nef Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NefProd.lean

import Mathlib
import Definitions.hex_3a.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses3
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_3f.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianLifting_02f7672a419648e7
import Definitions.hex_dd.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PDivisibleGroupsOverOC_97c621ad7119cb85
import Definitions.hex_9c.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaNumberSU_2513f84e348263d7
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_fb.hex_9e.Thm_GlobalTheory_ClassSumCompare_approx
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_approx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CovTop
structure Slim : Prop where

  arForm : GlobalTheory.Published.ArFormExists

  arMix : GlobalTheory.Published.ArMix

  htProj : GlobalTheory.Published.HeightProjection

  chern : GlobalTheory.Published.ChernDegreeComplex

  volGe : GlobalTheory.Published.VolGe

  hs : GlobalTheory.Published.ArithHilbertSamuel

  kv : GlobalTheory.Published.KawamataViehweg

  nefProd : GlobalTheory.Published.NefProductNonneg

  nefRR : GlobalTheory.Published.NefRiemannRoch

  l2 : GlobalTheory.Published.L2ExtensionLogCanonical

  nadel : GlobalTheory.Published.NadelVanishingPair

  nonKlt : GlobalTheory.Published.IsolatedNonKltDivisor

  princ : GlobalTheory.Published.Principalisation

  chowCut : GlobalTheory.Published.ChowFormHyperplaneSection

  dr : GlobalTheory.Published.AbelianDeRhamStructure

  crys : GlobalTheory.Published.CrystallineDeRham

  dual : GlobalTheory.Published.DualAbelianScheme

  poinc : GlobalTheory.Published.PoincareDeRhamDuality

  lift : GlobalTheory.Published.AbelianLifting

  alg : GlobalTheory.Published.FormalAlgebraisation

  canExt : GlobalTheory.Published.DeRhamCanonicalExtension

  prism : GlobalTheory.Published.PrismaticDieudonneHodge

  pdiv : GlobalTheory.Published.PDivisibleGroupsOverOC

  tam : GlobalTheory.Published.TamagawaNumberSU

  ray : GlobalTheory.Published.RayClassFieldSt

  approx : GlobalTheory.Published.StrongApproxSU

  green : GlobalTheory.Published.GreenSeriesSt

  good : GlobalTheory.Published.GoodChernNumbers

  push : GlobalTheory.Published.FlagPushForward

  homExt : GlobalTheory.Published.SemiAbelianHomExtension

  sieg : GlobalTheory.Published.SiegelToroidalIntegral

  fan : GlobalTheory.Published.ToroidalChartsForFan
structure Idle : Prop where

  p7 : GlobalTheory.Published.GaussBonnetUnitary

  p9 : GlobalTheory.Published.WeberRayFieldSt

  p10 : GlobalTheory.Published.ComplexMultiplicationJSt

  p11 : GlobalTheory.Published.CMCurveGoodOutsidePrimeSt

  p15 : GlobalTheory.Published.CuspidalMirabolic

  p17 : GlobalTheory.Published.CanonKeySt

  p21 : GlobalTheory.Published.SuccMinTransference

  p24 : GlobalTheory.Published.PolExtSt

  q5 : GlobalTheory.Published.PrismaticDieudonne

  q14 : GlobalTheory.Published.DbarCompleteKaehler

  q17 : GlobalTheory.Published.SerreTateGoodReductionSt

  q19 : GlobalTheory.Published.AbelianDieudonne

  g3 : GlobalTheory.Published.DeRhamVectorExtension
end GlobalTheory.CovTop


