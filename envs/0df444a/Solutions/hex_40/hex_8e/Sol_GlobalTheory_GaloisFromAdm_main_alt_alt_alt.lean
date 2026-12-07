-- Prove2me | solution 1 for GlobalTheory.GaloisFromAdm.main_alt_alt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:54.183415+00:00
-- url     : https://prove2.me/submissions/b3845451-b391-4f47-8efe-85c442952576

import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepsCuspidal
import Definitions.hex_0a.hex_8e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_CuspOfCq
import Mathlib
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MainAltAltAltTer
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f5.hex_39.Thm_Formalism_MainNotions_N_FamilyRepresentationConstants_placesOver_finite
import Theorems.hex_8c.hex_c8.Thm_Formalism_MainNotions_SumRepresentations_placesOver_finite
import Theorems.hex_a0.hex_95.Thm_GlobalTheory_GaloisFromAdm_placesOver_finite
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_a9.hex_5b.Thm_GlobalTheory_TwistLG_placesOver_finite
import Theorems.hex_4e.hex_cd.Thm_GlobalTheory_WeilDeligne_WD_unr_tw
import Theorems.hex_c1.hex_f2.Thm_P2M_UpperTheory_GalN_weak__67062ab841f9
import Theorems.hex_6d.hex_4d.Thm_P2M_UpperTheory_GalS_weak__9c33bcbba6a0
import Theorems.hex_53.hex_f6.Thm_P2M_UpperTheory_Lit_Car_weak__9d829a2d6564
import Theorems.hex_a1.hex_bc.Thm_UpperTheory_GalN_RelW_eq_of_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
open GlobalTheory GlobalTheory.GaloisFromAdm
namespace GlobalTheory.GaloisFromAdm
theorem _root_.solution : ∀ D : D7, _root_.Formalism.MainNotions.SumRepresentations.adm2_alt D → GlobalTheory.BlockComplement.GaloisRepsCusp D := by
  intro D h i a ha π hc hr
  obtain ⟨ρ, hcont, hss, haway, -⟩ := (_root_.UpperTheory.GalS.weak' h i).1 a ha π hc hr
  refine ⟨ρ, hcont, hss, ?_⟩
  have hfin := placesOver_finite D (D.nd.l i) (Fact.out : (D.nd.l i).Prime).ne_zero
  filter_upwards [D.naut.locG_unr_ae π, hfin.eventually_cofinite_notMem] with w hu hw B φ hB hφ
  rw [D.naut.wdOf_frob i ρ w hw hcont (by rw [(haway w hw).eq_of_unr ((D.naut.unr_tw _ _).2 hu)]; exact (D.naut.unr_tw _ _).2 hu) B φ hB hφ,
    (haway w hw).eq_of_unr ((D.naut.unr_tw _ _).2 hu)]
  rfl
end GlobalTheory.GaloisFromAdm
