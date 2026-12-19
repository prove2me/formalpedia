-- Prove2me | Definitions.hex_4f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnChoiceCloudBoundLeExplicit
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnChoiceCloudBoundLeExplicit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T08:27:55.750876+00:00
-- url     : https://prove2.me/theorems/4f1ab5f8-8857-5a61-9ded-061b31fbd32b
-- title:
--   Column Choice Cloud Bound Le Explicit
-- statement:
--   Definitions and structural lemmas for Column Choice Cloud Bound Le Explicit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnChoiceCloudBoundLeExplicit.lean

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
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
namespace GlobalTheory.Mem.Top.Bl.CloudRec
def ScaleOK (K : Ctx) : Prop :=
  ∀ R : Ranks, RankVal K.s R →
    16 * (R.k : ℝ) * (Delv K.s K.cD : ℝ) + R.k + 2 ≤ K.s.w'' R.n ∧ K.s.w'' R.n ≤ K.s.b
end GlobalTheory.Mem.Top.Bl.CloudRec
namespace GlobalTheory.Mem.Top.Bl.CloudRec
end GlobalTheory.Mem.Top.Bl.CloudRec
namespace GlobalTheory.Mem.Top.Bl.CloudRec
end GlobalTheory.Mem.Top.Bl.CloudRec
namespace GlobalTheory.Mem.Top.Bl.CloudRec
end GlobalTheory.Mem.Top.Bl.CloudRec
namespace GlobalTheory.Mem.Top.Bl
end GlobalTheory.Mem.Top.Bl


