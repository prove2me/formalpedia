-- Prove2me | Definitions.hex_f0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberFormsLayerTopStepChartConditions
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberFormsLayerTopStepChartConditions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T23:16:48.447543+00:00
-- url     : https://prove2.me/theorems/f0f56950-2ff8-5776-9219-5c3a873a9c3a
-- title:
--   Member Forms Layer Top Step Chart Conditions
-- statement:
--   Definitions and structural lemmas for Member Forms Layer Top Step Chart Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemberFormsLayerTopStepChartConditions.lean

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_f5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepTiesD
import Definitions.hex_7f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BaseLatticeSelfDualOfLocalEq
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartTies3Site
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChiFinOfGlevH
import Definitions.hex_03.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnifPow
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_1d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChainChartLocalUnitCharacterCompatibleLeve
import Definitions.hex_c5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChiDValuesAndCcTop
import Definitions.hex_ad.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedChainChartLevelCharactersRational
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.ChartsLv GlobalTheory.Mem.Top.KerOne.CertEq
noncomputable section
namespace GlobalTheory.Mem.Top.KerOne.CertEq.TopStep
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.MainNotions.G.CmpJ.PStabEq Matrix
open scoped TensorProduct
section Stab
variable {D : D7} {X0 : Formalism.L2.Herm.Herm0 D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
  {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)}
  {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {i : ℕ} {hi : i + 1 ≤ D.R.m}
end Stab
end GlobalTheory.Mem.Top.KerOne.CertEq.TopStep


