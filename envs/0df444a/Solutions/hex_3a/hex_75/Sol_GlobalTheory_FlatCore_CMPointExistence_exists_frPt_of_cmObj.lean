-- Prove2me | solution 1 for GlobalTheory.FlatCore.CMPointExistence.exists_frPt_of_cmObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T17:39:09.975131+00:00
-- url     : https://prove2.me/submissions/430160fa-a719-41d9-aaa8-692e7a437ab9

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_08.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesOnEqModel
import Definitions.hex_03.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmExistsHolds
import Definitions.hex_a1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodCmPointOfIntegralCmObject
import Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodCmPointAtCmBasisFrame
import Definitions.hex_74.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalLatticeFrameFlagDomainStatement
import Definitions.hex_9f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmLatticeDataUnfoldingSignatureOneZeroStatement
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmGoodReductionPointOnComponent
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_55.hex_40.Thm_GlobalTheory_LamF_Ind_lamInd
import Theorems.hex_f7.hex_23.Thm_GlobalTheory_LamF_LetterEigen_letter_eigen
import Theorems.hex_20.hex_79.Thm_GlobalTheory_LamF_exists_lamLetters_isGood
import Theorems.hex_f0.hex_6e.Thm_GlobalTheory_LamF_exists_lamObjGood_of_cmObj
import Theorems.hex_6b.hex_59.Thm_GlobalTheory_LamF_isFibreOf_iff_isPolFibre
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_be.hex_be.Thm_GlobalTheory_T_exists_framedPoint_of_lie_eigenbasis
import Theorems.hex_48.hex_62.Thm_GlobalTheory_T_isEigenvectorAt_of_model
import Theorems.hex_eb.hex_9f.Thm_GlobalTheory_T_principalTriple_pullback
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_90.hex_1c.Thm_GlobalTheory_homExtension_semiAbelian_dvr_unconditional
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlatCore GlobalTheory.FlatCore.CMPointExistence
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
set_option maxHeartbeats 1000000
namespace GlobalTheory.FlatCore.CMPointExistence
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (K : Type) [Field K] [NumberField K] [Algebra c.F K] (ρ : 𝓞 K) (σ : K →+* ℂ) (X : CMObj H K ρ σ Dw.p Dw.q) (La : ℝ) (x : Sp K ⟶ Xo.X) (Φ : FibKey Xo K x) (_ : SABMap Φ.T.t X.B.t (spMap (algebraMap (𝓞 K) K))), (∀ τ, τ ∈ LamF.psiSet H ↔ LamF.labK c K τ (H.rt : E) = (ρ : K)) → (∀ j (τ : E →+* ℂ), ‖τ (X.hh j : E)‖ ≤ La ^ 2) → x ≫ Xo.s = sOf c K → ∃ y : FrPt Xo c K, y.x = x := by
  intro E _ _ _ H Dw l Xo c _ hstar K _ _ _ ρ σ X La x Φ m' hρ hLa hx
  have hfib : LamF.IsFibreOf X.B.pol Φ.key (LamF.gmap K) m'.φ :=
    (LamF.isFibreOf_iff_isPolFibre (𝓞 K) K (algebraMap (𝓞 K) K) X.B.pol Φ.key m'.φ).2
      ((GlobalTheory.T.principalTriple_pullback E H (𝓞 K) K (algebraMap (𝓞 K) K) X.B).2 Φ.T m' inferInstance).2.1
  obtain ⟨oa, oaΨ, oa', xΨ, x', φΨ, φ', τΨ, τ', ℓΨ, ℓ', Tl, LamL, hoa, -, -, hgood⟩ :=
    LamF.exists_lamObjGood_of_cmObj GlobalTheory.firstFiveLaws.2.1.secTwist GlobalTheory.thetaUnifAV_all GlobalTheory.firstFiveLaws.1
      GlobalTheory.homExtension_semiAbelian_dvr_unconditional E H l c hstar K ρ σ Dw.p Dw.q X La hρ hLa Φ.key m'.φ hfib
  obtain ⟨L, hL, hm⟩ := LamF.exists_lamLetters_isGood E H l c _ _ _ _ La hgood
  have hdet := LamF.Ind.lamInd E H l c hstar _ _ _ _ La hgood L hL
  have heig := LamF.LetterEigen.letter_eigen E H l c _ _ _ _ La hgood L hL
  obtain ⟨mm, e, src, U, ℓ⟩ := L
  have hmm : mm = Dw.mult := by
    funext b
    unfold Datum.mult
    split_ifs with h
    · exact (hm b).1 h
    · exact (hm b).2 h
  subst hmm
  choose w hw hU using hL.2.2.1
  obtain ⟨y, hy, -, -⟩ := GlobalTheory.T.exists_framedPoint_of_lie_eigenbasis E H Dw l Xo c K x Φ e U w hx hdet hU (fun τ i =>
    GlobalTheory.T.isEigenvectorAt_of_model E H Dw l Xo c K x Φ.T.t X.B.t Φ.m m' τ (w (e ⟨τ, i⟩)) (fun a => by
      have h := heig τ i (w (e ⟨τ, i⟩)) (hw _) a
      rw [← hoa]
      exact h))
  exact ⟨y, hy⟩
end GlobalTheory.FlatCore.CMPointExistence
