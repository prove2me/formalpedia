-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.Coef.Idx.ratM_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T01:59:19.751487+00:00
-- url     : https://prove2.me/submissions/655e3f15-a6f7-47bd-b441-e52c36e0f555

import Mathlib
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIsoRel
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsAppTopOfSection
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_da.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmSpMapUnitOn
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishTorsion
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_e5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisGen
import Theorems.hex_ab.hex_92.Thm_GlobalTheory_Poinc_Sep_Coef_Idx_ratM_const
import Theorems.hex_13.hex_00.Thm_GlobalTheory_ArcTransport_exists_transport
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_79.hex_48.Thm_GlobalTheory_InducingAut_exists_transport
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_2c.hex_62.Thm_GlobalTheory_ModelSum_exists_transport
import Theorems.hex_c4.hex_48.Thm_GlobalTheory_Poinc_Sep_Coef_exists_transport
import Theorems.hex_ea.hex_13.Thm_GlobalTheory_Poinc_Sep_Coef_ratM_const
import Theorems.hex_43.hex_8f.Thm_GlobalTheory_PrimeSection_exists_transport
import Theorems.hex_28.hex_d2.Thm_GlobalTheory_ThetaSpan_exists_transport
import Theorems.hex_fb.hex_20.Thm_GlobalTheory_ThetaTranslate_exists_transport
import Theorems.hex_08.hex_40.Thm_GlobalTheory_TripleGlueMap_exists_transport
import Theorems.hex_28.hex_66.Thm_GlobalTheory_UT_PullDescent_exists_transport
import Theorems.hex_c3.hex_40.Thm_GlobalTheory_UU_BiTransport_exists_transport
import Theorems.hex_aa.hex_09.Thm_GlobalTheory_UnifUniq_exists_transport
import Theorems.hex_cb.hex_c5.Thm_GlobalTheory_ZH_CrdMove_exists_transport
import Theorems.hex_82.hex_d9.Thm_GlobalTheory_ZH_SecCoord_exists_transport
import Theorems.hex_fd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_transport
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Coef GlobalTheory.Poinc.Sep.Coef.Idx
open GlobalTheory.Poinc.Sep.Coef (om exists_transport)
variable {Jx V₁ W₀ K : Type} [CommRing V₁] [CommRing W₀] [Field K] {A : Over (Sp V₁)} [GrpObj A] {B₀ : Over (Sp W₀)}
  [GrpObj B₀] (f : W₀ →+* V₁) (q : Jx → (A.left ⟶ B₀.left))
variable (ev : V₁ →+* K) (k₀ : Subfield K)
variable {f q ev k₀}
namespace GlobalTheory.Poinc.Sep.Coef.Idx
theorem _root_.solution (h1 : RatP q k₀ (1 : Over.mk (spMap ev) ⟶ A).left) :
    RatM q ev k₀ (1 : Over.mk (spMap ev) ⊗ A ⟶ A).left := by
  have := ratM_const 1 h1
  rwa [MonObj.comp_one] at this
end GlobalTheory.Poinc.Sep.Coef.Idx
