-- Prove2me | solution 1 for GlobalTheory.GalBridge.galoisRepOfPolarizedPair_of_polarizedGaloisRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:37:50.687662+00:00
-- url     : https://prove2.me/submissions/d28ae654-d7e8-48c2-9504-d1cc14a4daab

import Mathlib
import Definitions.hex_5f.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedGaloisRepPublished_da19d98d5139afde
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityUniqueOfStatement
import Definitions.hex_ba.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfRegularAlgebraicPolarizedPStatement
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_2a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeLAdicCharacterAndPrincipalIdealSt
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlobalArtinReciprocityHolds
import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisRepOfPolarizedPairOfHyps
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_a7.Thm_GlobalTheory_CapAdInv_cap_commute_rt_infGL
import Theorems.hex_39.hex_f5.Thm_GlobalTheory_CuspRep_commute_cap_finRep
import Theorems.hex_df.hex_b8.Thm_GlobalTheory_CuspRep_commute_cap_lie
import Theorems.hex_cc.hex_e3.Thm_GlobalTheory_CuspRep_hasInfChar_infChar_of_commute
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b5.hex_e2.Thm_GlobalTheory_Published_GlobalArtinReciprocity_heckeLAdicCharacter_and_principalIdealSt
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4b.hex_40.Thm_GlobalTheory_T_isAlgebraicHeckeChar_of_regularAlgebraic_polarizedPair
import Theorems.hex_a8.hex_f9.Thm_GlobalTheory_T_reciprocity_unique_of
import Theorems.hex_09.hex_25.Thm_GlobalTheory_TheRec_RecUnique_isTheRec_of_isRec
import Theorems.hex_49.hex_d0.Thm_GlobalTheory_WeilDeligne_isWDOf_wdOf
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_globalArtinReciprocity_holds
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.Published GlobalTheory.TheRec GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.GalBridge
namespace GlobalTheory.GalBridge
theorem _root_.solution :
    LocalLanglandsExists → LocalConverseGL → LanglandsExhaustionGL → IrreducibleAdmissibleGL →
      StandardFunctorsFiniteLength → PolarizedGaloisRepPublished → GaloisRepOfPolarizedPair := by
  intro h1 h2 h3 h4 h5 H
  have hU : RecUnique := GlobalTheory.T.reciprocity_unique_of h1 h2 h3 h4 h5
  intro E Ω _ _ _ _ _ _ l _ ι a ha π χ hr hp
  obtain ⟨r, wt, HT, P⟩ := H E Ω l ι a ha π χ hr hp
  obtain ⟨n, hn⟩ := GlobalTheory.T.isAlgebraicHeckeChar_of_regularAlgebraic_polarizedPair E a ha π χ hr hp
  haveI : IsAlgClosure (maximalRealSubfield E) Ω := ⟨IsAlgClosure.isAlgClosed E, Algebra.IsAlgebraic.trans _ E Ω⟩
  obtain ⟨art, hart, hL⟩ :=
    (GlobalArtinReciprocity.heckeLAdicCharacter_and_principalIdealSt GlobalTheory.globalArtinReciprocity_holds).1
      (maximalRealSubfield E) Ω
  obtain ⟨μ, ⟨hμc, hμ⟩, -⟩ := hL l ι χ n hn
  have hμ' : IsLAdicCharOf ι χ μ := ⟨hμc, art, n, hart, hn, hμ⟩
  have hcont : Continuous fun g => ((r g : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)) :=
    Units.continuous_val.comp P.cont
  have hcap : ∀ (τ : E →+* ℂ) (u : ℂ) (o : Op E a), Commute (cap (a := a) τ u) (act o) := by
    intro τ u o
    cases o with
    | fin k => exact commute_cap_finRep τ u k
    | cpt k => exact GlobalTheory.CapAdInv.cap_commute_rt_infGL E a τ u _
    | lie X => exact commute_cap_lie τ u X
  refine ⟨r, wt, HT, ?_⟩
  exact
    { cont := P.cont
      ss := P.ss
      pol := ⟨μ, hμ', P.pol μ hμ'⟩
      away := fun w hl A h rc hrc σ hσ => by
        rw [← P.away w hl A h rc (hU.isTheRec_of_isRec hrc) σ hσ]
        exact isWDOf_wdOf (h := h) hl ι hcont
      pure := fun w hl A h => ⟨wdOf h hl ι r, isWDOf_wdOf (h := h) hl ι hcont, P.pure w hl A h⟩
      weights := fun τ => P.weights τ _ (hasInfChar_infChar_of_commute E a hcap (CG.mk π) (ι.toRingHom.comp τ))
      weights_conj := P.weights_conj
      above := fun Pr AI hT w A h O _ _ _ Bw hj =>
        let Q := P.above Pr AI hT w A h O Bw hj
        { deRham := Q.deRham
          jumps := Q.jumps
          iwahori := fun σ hσ hI =>
            ⟨(Q.iwahori σ hσ hI).1, fun rc hrc => (Q.iwahori σ hσ hI).2 rc (hU.isTheRec_of_isRec hrc)⟩
          crys := Q.crys } }
end GlobalTheory.GalBridge
