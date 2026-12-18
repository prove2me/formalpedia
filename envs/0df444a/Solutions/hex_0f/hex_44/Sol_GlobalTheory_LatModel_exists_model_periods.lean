-- Prove2me | solution 1 for GlobalTheory.LatModel.exists_model_periods
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T21:49:21.868458+00:00
-- url     : https://prove2.me/submissions/9f56ceec-7f0f-4254-8aea-67533c2344cc

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_83.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SzPeriodsOfTangent
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall
import Definitions.hex_03.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumUnramifiedAlmostAllStatement
import Definitions.hex_dc.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedMultiplicationSubmoduleStableStatement
import Definitions.hex_e3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanProjInclRationalStatement
import Definitions.hex_ff.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianEvaluationNonarchimedeanStatement
import Definitions.hex_42.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionIsPairStatement
import Definitions.hex_a6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldLatticeIntegrality
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_a3.hex_4e.Thm_GlobalTheory_LatModel_Eventually_and
import Theorems.hex_ad.hex_f7.Thm_GlobalTheory_LatModel_sz_period_of_tangent
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_19.hex_c4.Thm_GlobalTheory_T_cm_order_l_adic_endomorphism_integral
import Theorems.hex_76.hex_9c.Thm_GlobalTheory_T_cm_order_uniformization_exists
import Theorems.hex_7d.hex_a9.Thm_GlobalTheory_T_eventually_place_ring
import Theorems.hex_76.hex_fe.Thm_GlobalTheory_T_exists_place_ring_over_prime
import Theorems.hex_ff.hex_4f.Thm_GlobalTheory_T_integral_lattice_l_adic_congruence
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatModel
namespace GlobalTheory.LatModel
theorem _root_.solution : GlobalTheory.Published.PeriodComparison → GlobalTheory.Published.SerreTateGoodReductionSt → GlobalTheory.Published.AbelianDeRham → GlobalTheory.Published.AbelianDualCrystal →
  GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex.PolarisationModule →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (I : Type) [Fintype I] (d : ℕ)
    (φ : I → E →+* ℂ), GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.IsFieldData d φ → ∀ (𝔣 : Ideal (OF E)) (Λ : PeriodPair), IsBaseCond 𝔣 → GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.IsIntLattice d Λ →
    ∀ (l : ℕ) [Fact l.Prime] (Q : Finset (HeightOneSpectrum (OF E))), IsFinSetSplitPlacesCoprimeConductor 𝔣 Q → (∀ q ∈ Q, (l : OF E) ∉ q.asIdeal) →
    ∀ y : (Af E)ˣ, OneOver l y → ∀ (lam : algebraicClosure ℚ ℂ →+* ℂ_[l]) (Ω : ℂ), Ω ^ 12 = latDisc Λ →
    ∃ (𝔠 : FracId (FR E)) (R : Subring ℂ) (_ : IsPlaceRing E l lam R) (X₀ : Obj (FR E) 𝔠 (Sp R)) (X : Obj (FR E) 𝔠 (Sp ℂ))
      (U : Unif φ (lattice (condQ 𝔣 Q) y) 0 X) (p : X.A.left ⟶ X₀.A.left) (cm : OAct (orderC (condQ 𝔣 Q)) X₀.A),
      X.IsPullBy X₀ (spMap R.subtype) p ∧
      (∀ a : OF E, cm.act (GlobalTheory.IndefiniteRowSideFullHecke.DifferentConductorValuations.ofF (condQ 𝔣 Q) a) = X₀.rm.act a) ∧
      (∀ a : orderC (condQ 𝔣 Q), ∃ (α : X.A ⟶ X.A) (_ : IsMonHom α), α.left ≫ p = p ≫ (cm.act a).left ∧
        ∀ w, U.u.ex (fun j ↦ φ (U.e j) (a : E) * w j) = U.u.ex w ≫ α) ∧
      ∀ (i : I) (e : X₀.Lie →ₗ[R] R) (a : ℂ), IsPeriodGen X₀ U p i e a → a ≠ 0 → Sz l lam (a0 𝔣 l) (a / Ω) := by
  intro hPer hST hDR hDC hPol E _ _ _ _ I _ d φ hF 𝔣 Λ h𝔣 hΛ l _ Q hQ hQl y hy lam Ω hΩ
  have hc : condQ 𝔣 Q ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    refine mul_ne_zero (by rw [Ideal.zero_eq_bot]; exact h𝔣.1) (Finset.prod_ne_zero_iff.2 fun q _ ↦ ?_)
    rw [Ideal.zero_eq_bot]; exact q.ne_bot
  obtain ⟨𝔠, X, U, hend⟩ := GlobalTheory.T.cm_order_uniformization_exists E I d φ hF (condQ 𝔣 Q) y hc
  obtain ⟨k₀, R₀, hk₀, hR₀, hR₀k, G₀, _, p₀, P₀, Ψ₀, hG₀, hp₀, hΨ₀, hΨf, hΨfl, hΨs, htan⟩ :=
    GlobalTheory.T.integral_lattice_l_adic_congruence hST hDC E I d φ hF 𝔣 Λ h𝔣 hΛ l Q hQ hQl y hy lam Ω hΩ 𝔠 X U
  obtain ⟨k, hk, H⟩ := (GlobalTheory.T.cm_order_l_adic_endomorphism_integral hDC hDR E I φ hF.2.2.2.2.2.2.1 (condQ 𝔣 Q) y hc l lam 𝔠 X U hend k₀ R₀ hk₀ hR₀ hR₀k
    G₀ p₀ P₀ Ψ₀ hG₀ hp₀ hΨ₀ hΨf hΨfl hΨs).and (GlobalTheory.T.eventually_place_ring E l lam)
  obtain ⟨R, hR⟩ := GlobalTheory.T.exists_place_ring_over_prime l lam k hk
  obtain ⟨⟨X₀, p, cm, hpb, hrm, hcm, hlie⟩, hplace⟩ := H R hR
  refine ⟨𝔠, R, hplace, X₀, X, U, p, cm, hpb, hrm, fun a ↦ ?_, fun i e a he _ ↦ ?_⟩
  · obtain ⟨α, hα, hα'⟩ := hend a
    exact ⟨α, hα, hcm a α hα hα', hα'⟩
  · obtain ⟨v₀, v', W, htv, hvv, hW, hW0, hsz⟩ := htan i
    obtain ⟨v, hv⟩ := hlie v₀ v' htv hvv
    exact sz_period_of_tangent hplace he hv hW hW0 hsz
end GlobalTheory.LatModel
