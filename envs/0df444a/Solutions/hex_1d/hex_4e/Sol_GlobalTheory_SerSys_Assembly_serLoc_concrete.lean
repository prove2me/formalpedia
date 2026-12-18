-- Prove2me | solution 1 for GlobalTheory.SerSys.Assembly.serLoc_concrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T10:43:57.276566+00:00
-- url     : https://prove2.me/submissions/7bf8648a-bcdd-49ed-88b1-0b620f32cd7a

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_d4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroSupercuspidalCuspidalModule
import Definitions.hex_50.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTypePlaceCompletionIdent
import Definitions.hex_c3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsClassMapCorrespondence
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameParameterCoupled
import Definitions.hex_8f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSupportCompatibleStatement
import Definitions.hex_90.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaInvariantUnderUnramifiedTwistOfWeilDelignStatement
import Definitions.hex_37.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCompatibilityOfClassMapsStatement
import Definitions.hex_96.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CentralOfTameCoupled
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_01.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_gen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6a.hex_df.Thm_GlobalTheory_DepthZeroCusp_depthZeroCuspidal
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_0d.hex_6c.Thm_GlobalTheory_SerSys_Bridge_serLoc_of_ties
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_0e.hex_b1.Thm_GlobalTheory_T_inertiaInvariantUnderUnramifiedTwist_of_weilDeligne
import Theorems.hex_23.hex_55.Thm_GlobalTheory_T_local_compatibility_of_class_maps
import Theorems.hex_cb.hex_ad.Thm_GlobalTheory_T_tame_support_compatible
import Theorems.hex_ee.hex_d7.Thm_GlobalTheory_TameRecord_tameParam_record
import Theorems.hex_bb.hex_82.Thm_GlobalTheory_TypeIdent_nonempty_ident
import Theorems.hex_1d.hex_ac.Thm_GlobalTheory_TypeRec_Model_nonempty_ident
import Theorems.hex_d7.hex_73.Thm_GlobalTheory_TypeRec_exists_isRc_isClassMap
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.Assembly
namespace GlobalTheory.SerSys.Assembly
theorem _root_.solution : GlobalTheory.NRows.Hypotheses₂ → Green → GlobalTheory.Published.ZelevinskyPolynomialRing →
    GlobalTheory.Published.DepthZeroInertia → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : GlobalTheory.NPin.Pin hL D)
    (L : ∀ k, LabelDatum (D.host.g k)), LabTie D L →
    (∀ k v, ∃ κ : IsLocalRing.ResidueField (D.nd.plOm.1 (D.naut.plGw k v)) ≃+* Formalism.CyclotomicNorms.Fbar (D.host.g k),
      TameCoupled (D.nd.plOm.1 (D.naut.plGw k v)) κ (D.ntypes.tg k v) (L k).gen) →
    GlobalTheory.HeightCounting.Up.CenLoc D P.M → GlobalTheory.TypeLeaf.SerLoc D := by
  intro hPr hG hZ hDZ hL D P L hLT hκ hCen
  obtain ⟨I⟩ := GlobalTheory.TypeIdent.nonempty_ident D
  obtain ⟨rc, hrc, hcl⟩ := GlobalTheory.TypeRec.exists_isRc_isClassMap hL D P.T I
  refine GlobalTheory.SerSys.Bridge.serLoc_of_ties D L rc hG hLT (GlobalTheory.T.inertiaInvariantUnderUnramifiedTwist_of_weilDeligne D P.T)
    (GlobalTheory.T.local_compatibility_of_class_maps hPr hL D P I rc hrc hcl hCen) (GlobalTheory.T.tame_support_compatible hZ hL D P.T I rc hrc)
    (fun k => GlobalTheory.DepthZeroCusp.depthZeroCuspidal (D.host.g k)) ?_
  intro k v
  obtain ⟨κ, hκ'⟩ := hκ k v
  exact GlobalTheory.TameRecord.tameParam_record hDZ hL D P.T I rc hrc L k v κ hκ'
end GlobalTheory.SerSys.Assembly
