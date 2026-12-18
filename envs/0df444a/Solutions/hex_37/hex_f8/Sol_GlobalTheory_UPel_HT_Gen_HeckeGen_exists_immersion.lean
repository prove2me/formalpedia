-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Gen.HeckeGen.exists_immersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T07:32:31.341237+00:00
-- url     : https://prove2.me/submissions/b5585c30-5d58-4a8e-a32c-dd33476eec40

import Mathlib
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsGHeckeMapForget
import Definitions.hex_01.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericHeckeMap
import Definitions.hex_58.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeTranslateHarrisTaylorPullbackBase
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibreStatement
import Definitions.hex_61.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjectiveStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ba.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanPureDecomposition
import Theorems.hex_13.hex_e0.Thm_P2M_GlobalTheory_UPel_HT_Gen_HeckeGen_spMap_id__596c83a66d2f
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0a.hex_b6.Thm_GlobalTheory_T_exists_open_closed_immersion_genModel_to_fibre
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_da.hex_01.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_spMap_id__32fc6f0130a5
import Theorems.hex_9f.hex_ce.Thm_P2M_GlobalTheory_DualOpen_SmallExt_spMap_id__8b007baf91a9
import Theorems.hex_2b.hex_8f.Thm_P2M_GlobalTheory_Frames_ChgOf_spMap_id__05da0a6ac2da
import Theorems.hex_01.hex_2d.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_id__b5c209050a05
import Theorems.hex_a6.hex_2e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_id__02584de24f07
import Theorems.hex_f9.hex_bb.Thm_P2M_GlobalTheory_LevActs_spMap_id__aabab4003479
import Theorems.hex_8b.hex_5b.Thm_P2M_GlobalTheory_LevelCover_spMap_id__a96cf4ec904c
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db
import Theorems.hex_3c.hex_e5.Thm_P2M_GlobalTheory_PowGerm_UnivJets_spMap_id__2f109eb4c8e4
import Theorems.hex_3d.hex_0a.Thm_P2M_GlobalTheory_SiegAct_spMap_id__2dc5a5a6f0b3
import Theorems.hex_bb.hex_33.Thm_P2M_GlobalTheory_SiegTanShift_spMap_id__c173cb5a9041
import Theorems.hex_1d.hex_50.Thm_P2M_GlobalTheory_SiegelSqrt_spMap_id__da1d1c171616
import Theorems.hex_7a.hex_d1.Thm_P2M_GlobalTheory_UPel_HT_RepTangent_spMap_id__a6b4f1adaf0b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.HeckeGen
variable {p : ℕ} [Fact p.Prime] {D : Datum p}
open MonObj HeckeRestrict
variable {R : Type} [CommRing R]
variable [Algebra ℚ R]
namespace GlobalTheory.UPel.HT.Gen.HeckeGen
theorem _root_.solution [IsNoetherianRing R] (gb : GBase D.toG R) (N : ℕ) (h3 : 3 ≤ N) (hN : N.Coprime p)
    (M : Model (baseAt gb) N) (X : GenModel gb N) :
    ∃ i : X.X ⟶ M.X, IsOpenImmersion i ∧ IsClosedImmersion i ∧ i ≫ M.s = X.s ∧ IsGPull X.univ M.univ i := by
  obtain ⟨j, h1, h2, h3, h4⟩ := GlobalTheory.T.exists_open_closed_immersion_genModel_to_fibre p D R (baseAt gb) R (RingHom.id R) gb rfl (fun _ => rfl) N h3 hN M X
  haveI : IsIso (spMap (RingHom.id R)) := by rw [spMap_id']; infer_instance
  refine ⟨j ≫ pullback.fst _ _, inferInstance, inferInstance, ?_, h4⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, h3, spMap_id', Category.comp_id]
end GlobalTheory.UPel.HT.Gen.HeckeGen
