-- Prove2me | Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:20:52.219091+00:00
-- url     : https://prove2.me/theorems/6b76b840-113e-507e-8ace-74deff4625d6
-- title:
--   Cech Gluing Of Kodaira Spencer Relation
-- statement:
--   Definitions and structural lemmas for Cech Gluing Of Kodaira Spencer Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechGluingOfKodairaSpencerRelation.lean

import Mathlib
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransl
import Definitions.hex_24.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChartPtChartPt
import Definitions.hex_90.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineHomOfField
import Definitions.hex_79.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomAddEpsMul
import Definitions.hex_c5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformationChartPointReductionEqSpecialFibreStatement
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeformationChartPointSpecMapStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentOfFibrePullbackTangentAtChartStatement
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenInfOfSeparatedOverAffineOpenStatement
import Definitions.hex_9b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearCombinationTangentVectorsAffineOpenStatement
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstOrderDeformationPointsDifferEpsAllOpensStatement
import Definitions.hex_a6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranslateOfTangentVectorFibreToGroupSchemeStatement
import Definitions.hex_5d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDerivativeTransitionUnitsIsoLineBundlesStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
open GlobalTheory.CechKS
namespace GlobalTheory.CechKS
end GlobalTheory.CechKS


