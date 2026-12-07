-- Prove2me | solution 2 for GlobalTheory.DualTwistCrys.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:44:53.623233+00:00
-- url     : https://prove2.me/submissions/e7bc7053-5957-4d14-97ec-168a8861820d

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_9e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInclusion
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
import Definitions.hex_a1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistLocC
import Definitions.hex_bc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLocalCoefficients
import Theorems.hex_3b.hex_3b.Thm_GlobalTheory_DualTwistCrys_crys_bridge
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
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.DualTwistCrys
namespace GlobalTheory.DualTwistCrys
theorem _root_.solution : GlobalTheory.Published.FontaineBcris → ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r → SumRepresentations.At.G2 D.nd D.naut i r → D.nd.l i ≠ D.host.g 0 → D.nd.l i ≠ D.host.g 1 → GlobalTheory.PtCore.ChiOneE D i → ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (x : D.nd.X i), IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (TruncatedSeriesCountingIdentities.locC C (rDuO D.nd i r x))) :=
  fun _ D i r hR hCr h0 h1 hChi w hw C x =>
    dual_crys D i r w hw C x (tw_crys D i r w hw C x (crys_chi D i hChi w hw C)
      (crys_coef D i r w hw C x (crys_bridge D i r hR hCr h0 h1 w hw x)))
end GlobalTheory.DualTwistCrys
