-- Prove2me | solution 1 for UpperTheory.One.M.Ud.good_of_sph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:32:22.112854+00:00
-- url     : https://prove2.me/submissions/41d80f7f-b252-4aed-ac0e-902524a493f8

import Definitions.hex_44.hex_39.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowCondition
import Definitions.hex_43.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteGeneralOfOld
import Definitions.hex_f1.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_InertB
import Definitions.hex_43.hex_49.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_UnitaryReadS
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_ca.hex_e5.Thm_GlobalTheory_BCSupport_isSphericalFor_of_eq
import Theorems.hex_a5.hex_38.Thm_GlobalTheory_BCSupport_isSpherical_of_equiv
import Theorems.hex_16.hex_e8.Thm_GlobalTheory_BaseChangeBridge_isSpherical_of_equiv
import Theorems.hex_fc.hex_93.Thm_GlobalTheory_CohomologicalConjSelfDualTempered_UnrModel_kgl_eq_ko
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_bf.hex_62.Thm_GlobalTheory_EisCont_Dominated_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_03.hex_35.Thm_GlobalTheory_LGrp_isSpherical_iff
import Theorems.hex_a6.hex_68.Thm_GlobalTheory_LocLanglands_IsRec_isSpherical_iff
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_98.hex_4c.Thm_GlobalTheory_LocLanglands_SphFac_isSpherical_factor
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_1e.hex_71.Thm_GlobalTheory_OneFunctional_Iso_refl
import Theorems.hex_ad.hex_8d.Thm_GlobalTheory_RowPar_Spec_Sub_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_a4.hex_ea.Thm_GlobalTheory_SmGL_SphCompletion_isSpherical_iff
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_SphSupport_toral_and_good_of_isSpherical
import Theorems.hex_69.hex_d1.Thm_GlobalTheory_bernsteinZelevinskyFiniteness_holds
import Theorems.hex_84.hex_48.Thm_GroundTheory_Automorphic_Parabolic_Refines_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_58.hex_23.Thm_PI_SmithWork_Eqv_refl
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
open PositivityTheory.Rg.BcN UpperTheory.BaseChangeIdentities UpperTheory.Zero.LLC GlobalTheory.PRep
open UpperTheory UpperTheory.One UpperTheory.One.M UpperTheory.One.M.Ud
attribute [local instance] GlobalTheory.CuspRep.host_isCMField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BCSupport
namespace UpperTheory.One.M.Ud
theorem _root_.solution {E : Type} [Field E] [NumberField E] {c n : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n) (w : HeightOneSpectrum (𝓞 E))
    (σ : ∀ i, SmIrr (GL (Fin (N i)) (w.adicCompletion E))) (h1 : GlobalTheory.LGrp.IsSpherical (locProd h w σ) (GlobalTheory.LFun.KGL w n)) (i) :
    Good (clsOf (σ i)) := by
  haveI : CharZero (w.adicCompletion E) := charZero_of_injective_algebraMap (algebraMap E _).injective
  let e := prodIrrEquiv (k := w.adicCompletion E) h (fun i => (σ i).ρ) (fun i => (σ i).smooth) (fun i => (σ i).irred)
  have h1' : GlobalTheory.LGrp.IsSpherical (prodIrr (fun i => clsOf (σ i)) h) (GlobalTheory.LFun.KGL w n) := isSpherical_of_equiv e h1
  have h3 : GlobalTheory.SmGL.IsSpherical (prodIrr (fun i => clsOf (σ i)) h) :=
    isSphericalFor_of_eq (GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel.kgl_eq_ko w n) ((GlobalTheory.LGrp.isSpherical_iff _ _).1 h1')
  exact (GlobalTheory.SphSupport.toral_and_good_of_isSpherical GlobalTheory.bernsteinZelevinskyFiniteness_holds _ _
    (GlobalTheory.LocLanglands.SphFac.isSpherical_factor _ c n _ h _ _ (IsSubquotient.refl _) h3 i)).2
end UpperTheory.One.M.Ud
