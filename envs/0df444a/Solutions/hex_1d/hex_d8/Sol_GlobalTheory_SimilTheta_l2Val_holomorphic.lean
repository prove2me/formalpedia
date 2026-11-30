-- Prove2me | solution 1 for GlobalTheory.SimilTheta.l2Val_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:21:08.104944+00:00
-- url     : https://prove2.me/submissions/e704fbbb-507f-42b7-ad4b-6f249326c6f2

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_86.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLevelIffAut
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CubeTrivialisationOnUniformisingSpace
import Definitions.hex_d8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRepresentativesModSimilitudeTransposeStatement
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicCoordSimilitudeThetaProductStatement
import Definitions.hex_e6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaCharLevelOneAndHolomorphicParameterStatement
import Definitions.hex_aa.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaGeneratorPullbackMulConstInFramesStatement
import Definitions.hex_64.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimilitudeGeneratorEqExpInFramesStatement
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaUniformisationFrameEqAutomorphyMulStatement
import Definitions.hex_35.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MulTransposeEqOfTransposeMulEq
import Definitions.hex_21.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicThetaOfLevelBasis
import Theorems.hex_b1.hex_33.Thm_GlobalTheory_SimilTheta_ex_prod
import Theorems.hex_b1.hex_1e.Thm_GlobalTheory_SimilTheta_theta_eq
import Theorems.hex_52.hex_3e.Thm_GlobalTheory_SimilTheta_rho_eq
import Theorems.hex_2c.hex_12.Thm_GlobalTheory_SimilTheta_differentiableOn_prod
import Theorems.hex_7f.hex_f4.Thm_GlobalTheory_SimilTheta_eq_tors_add
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_CubeValues_ex_add_period
import Theorems.hex_5b.hex_7d.Thm_GlobalTheory_SimilTheta_aut_ne_zero
import Theorems.hex_a9.hex_42.Thm_GlobalTheory_T_exists_holomorphic_coord_similitudeThetaProduct
import Theorems.hex_dd.hex_f2.Thm_GlobalTheory_T_exists_perm_representatives_mod_similitude
import Theorems.hex_10.hex_d8.Thm_GlobalTheory_T_similitude_generator_eq_exp_in_frames
import Theorems.hex_59.hex_84.Thm_GlobalTheory_T_thetaChar_level_one_and_holomorphic_parameter
import Theorems.hex_8b.hex_c4.Thm_GlobalTheory_T_thetaUniformisation_frame_eq_automorphy_mul
import Theorems.hex_92.hex_73.Thm_GlobalTheory_T_theta_generator_pullback_mul_const_in_frames
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilTheta
variable {g : ℕ} (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L g)
omit x u
namespace GlobalTheory.SimilTheta
theorem _root_.solution : Out.Laws → ThetaUnifAV → ∀ (g m : ℕ) (a b : Fin g → ℂ) (al : Matrix (Fin 4) (Fin 4) ℤ) (Th : Fin (m ^ g) → (Fin g → Fin g → ℂ) → (Fin g → ℂ) → ℂ), charHalf g a b → 1 ≤ m → al.transpose * al = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) → LevBasis a b m Th → ∃ lam : (Fin g → Fin g → ℂ) → ℂ, DifferentiableOn ℂ lam (Key.phDom g) ∧ ∀ p ∈ Key.phDom g, ∀ (x : KeyIn ℂ) (h : x.P.g = g) (u : HolUnif x.P.A x.P.L g) (bs : Fin (m ^ x.P.g) → RR x m) (la : ℂˣ), Wit x h u (per p) a b → (∀ k, FnPw x u (bs k) (Th (k.cast (by rw [h])) p)) → IsSquareDeterminantComparison x m al bs la → (la : ℂ) = lam p := by
  intro _ _ g m a b al Th hab hm hal hTh
  obtain ⟨k, n, hkn⟩ := GlobalTheory.T.exists_perm_representatives_mod_similitude g m al hm hal
  choose qa hqa hqa' using fun I => GlobalTheory.T.exists_holomorphic_coord_similitudeThetaProduct g m a b al Th hab hm hal hTh (k I) (n I)
  refine ⟨fun p => (Matrix.of fun I => qa I p).det ^ (2 * m ^ 2) /
    (∏ I, ∏ r, aut (per p) a b (∑ c, al r c • k I c) (∑ c, al r c • n I c) 0) ^ 2, ?_, ?_⟩
  · simp only [div_eq_mul_inv]
    refine DifferentiableOn.fun_mul (DifferentiableOn.fun_pow ?_ _) (DifferentiableOn.fun_inv
      (DifferentiableOn.fun_pow ?_ _) fun p _ => pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun I _ => Finset.prod_ne_zero_iff.2 fun r _ => aut_ne_zero _ _ _ _ _ _))
    · simp only [Matrix.det_apply', Matrix.of_apply]
      exact DifferentiableOn.fun_sum fun σ _ => DifferentiableOn.const_mul
        (differentiableOn_prod _ fun I _ => hqa _ _) _
    · exact differentiableOn_prod _ fun I _ => differentiableOn_prod _ fun r _ =>
        ((GlobalTheory.T.thetaChar_level_one_and_holomorphic_parameter g a b hab).2.2 _ _ _).differentiableOn
  rintro p hp x h u bs la hW hb ⟨ξ, mu, w, Q, rho, hne, hker, hmu, hw, hnorm, hQ, hla⟩
  subst h
  have hlat : ∀ k n, lat (per p) k n ∈ u.Λ := fun k n => (hW.2.2.1 _).2 ⟨k, n, rfl⟩
  choose t ht using fun I r => u.ex_onto (ξ I r)
  have hk : ∀ I c, ∃ k' n', ∑ r, al r c • t I r = lat (per p) k' n' := fun I c => by
    refine (hW.2.2.1 _).1 ((u.ker _).1 ?_)
    rw [← ex_prod]
    simp only [ht]
    exact hker I c
  choose k' n' hk' using hk
  have hx : ∀ I (k n d e : Fin 4 → Fin x.P.g → ℤ), (∀ c, k' I c = k c + ∑ r, al r c • d r ∧ n' I c = n c + ∑ r, al r c • e r) →
      ∀ r, ξ I r = u.ex (tors (per p) al m k n r) := fun I k n d e h r => by
    rw [← ht, eq_tors_add hm hal (t I) k n d e (fun c => by rw [hk', (h c).1, (h c).2]) r,
      CubeValues.ex_add_period u _ _ (hlat _ _)]
  obtain ⟨σ, hσ⟩ := hkn k' n' (by
    rintro I I' hI ⟨d, e, h⟩
    obtain ⟨r, hr⟩ := hne I I' hI (IsLocalRing.closedPoint ℂ)
    exact hr (by rw [hx I _ _ d e h r, hx I' (k' I') (n' I') 0 0 (fun c => by simp) r]))
  have hξ : ∀ I r, ξ I r = u.ex (tors (per p) al m (k (σ I)) (n (σ I)) r) := fun I => by
    obtain ⟨d, e, h⟩ := hσ I
    exact hx I _ _ d e h
  obtain ⟨D, -, hD⟩ := GlobalTheory.T.theta_generator_pullback_mul_const_in_frames _ m x rfl u (per p) a b al hab hW hm hal mu hmu
  choose C _ hC using fun I => GlobalTheory.T.similitude_generator_eq_exp_in_frames _ m x rfl u (per p) a b al hab hW hm hal (k (σ I)) (n (σ I)) (ξ I) (hξ I) (w I) (hw I)
  have h₁ : ∀ I, (fun I' => C I * Q I I') = qa (σ I) p := fun I =>
    (hqa' (σ I) p hp _).1 (theta_eq x u hW.2.2.2.2.1 bs (fun i => Th i p) hb _ _ (ξ I) (hξ I) (w I) (C I) (hC I)
      (Q I) (hQ I))
  have h₂ := fun I => rho_eq x u hm hW.2.2.2.1 hlat (GlobalTheory.T.thetaUniformisation_frame_eq_automorphy_mul _ x rfl u (per p) a b hab hW) _ _ (ξ I) (hξ I) mu D hD
    (w I) (C I) (hC I) (rho I) fun q J hJ => ⟨(hnorm q J hJ).1, (hnorm q J hJ).2 I⟩
  have h₃ : (∏ I, C I) * Q.det = Equiv.Perm.sign σ * (Matrix.of fun I => qa I p).det := by
    rw [← Matrix.det_mul_column, ← Matrix.det_permute]
    congr 1
    ext I I'
    exact congrFun (h₁ I) I'
  have h₄ : (Matrix.of fun I => qa I p).det ^ 2 = ((∏ I, C I) * Q.det) ^ 2 := by
    rw [h₃, mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h₅ := Finset.prod_congr (s₁ := Finset.univ) rfl fun I _ => h₂ I
  rw [Finset.prod_mul_distrib, Finset.prod_pow,
    Equiv.prod_comp σ fun I => ∏ r, aut (per p) a b (∑ c, al r c • k I c) (∑ c, al r c • n I c) 0] at h₅
  beta_reduce
  rw [eq_div_iff (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun I _ => Finset.prod_ne_zero_iff.2 fun r _ =>
    aut_ne_zero _ _ _ _ _ _)), hla, Finset.prod_pow, _root_.mul_assoc, ← mul_pow, h₅, pow_mul (Matrix.det (Matrix.of _)), h₄]
  ring
end GlobalTheory.SimilTheta
