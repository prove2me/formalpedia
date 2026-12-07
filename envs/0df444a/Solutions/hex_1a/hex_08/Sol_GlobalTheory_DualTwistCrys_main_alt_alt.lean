-- Prove2me | solution 1 for GlobalTheory.DualTwistCrys.main_alt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:45:35.666761+00:00
-- url     : https://prove2.me/submissions/b726c654-1dcb-411d-86e1-8af1000eafac

import Definitions.hex_bc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLocalCoefficients
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_f3.hex_58.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CrysBridge
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_3a.hex_69.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MainAltAltFurther
import Theorems.hex_80.hex_b6.Thm_GlobalTheory_CrysFromGTwo_crys_chi
import Theorems.hex_ee.hex_e3.Thm_GlobalTheory_CrysFromGTwo_crys_coef
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_3c.hex_cc.Thm_GlobalTheory_DualTwistCrys_crys_bridge_alt_alt
import Theorems.hex_c0.hex_5a.Thm_GlobalTheory_DualTwistCrys_crys_chi
import Theorems.hex_63.hex_54.Thm_GlobalTheory_DualTwistCrys_crys_coef
import Theorems.hex_88.hex_74.Thm_GlobalTheory_DualTwistCrys_dual_crys
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_DualTwistCrys_tw_crys


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.DualTwistCrys
namespace GlobalTheory.DualTwistCrys
theorem _root_.solution : GlobalTheory.Published.FontaineBcris → ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r → _root_.UpperTheory.GalS.G2a D.nd D.naut i r → D.nd.l i ≠ D.host.g 0 → D.nd.l i ≠ D.host.g 1 → GlobalTheory.PtCore.ChiOneE D i → ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (x : D.nd.X i), IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (TruncatedSeriesCountingIdentities.locC C (rDuO D.nd i r x))) :=
  fun _ D i r hR hCr h0 h1 hChi w hw C x =>
    dual_crys D i r w hw C x (tw_crys D i r w hw C x (crys_chi D i hChi w hw C)
      (crys_coef D i r w hw C x (_root_.GlobalTheory.DualTwistCrys.crys_bridge_alt_alt D i r hR hCr h0 h1 w hw x)))
end GlobalTheory.DualTwistCrys
