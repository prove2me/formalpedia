-- Prove2me | Definitions.hex_59.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_IsQuotTriv
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_IsQuotTriv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:43:13.097843+00:00
-- url     : https://prove2.me/theorems/59654db2-7780-57b0-aa52-68b06f864482
-- title:
--   Is Quot Triv
-- statement:
--   Definitions and structural lemmas for Is Quot Triv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/IsQuotTriv.lean

import Mathlib
import Definitions.hex_2f.hex_66.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_IntegOfMem
import Definitions.hex_77.hex_74.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_IsEtIdealOfPlace
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open UpperTheory.Gal.G3 (sp)
namespace UpperTheory.Gal.FiniteEtaleModels
structure IsQuot {E : Type} [Field E] {Γ : Type} [Group Γ] (X : G3.Tower (Sp E) Γ) (O : Type) [CommRing O] [Algebra O E]
    (K₀ : Subgroup Γ) (i : X.ι) {Y : Scheme.{0}} (pY : Y ⟶ Spec (CommRingCat.of O)) (π : X.Z i ⟶ Y) : Prop where
  ov : π ≫ pY = X.q i ≫ gen O E
  le : X.K i ≤ K₀
  idx : (X.K i).relIndex K₀ ≠ 0
  adm : ∀ u ∈ K₀, X.admitted i i u
  inv : ∀ u ∈ K₀, ∀ a b, X.tr i i u a b ≫ π = π
  fib : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x y : sp Ω ⟶ X.Z i), x ≫ π = y ≫ π → ∃ u ∈ K₀, ∃ a b, y = x ≫ X.tr i i u a b
  free : ∀ u ∈ K₀, ∀ a b (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : sp Ω ⟶ X.Z i), x ≫ X.tr i i u a b = x → u ∈ X.K i
  onto : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : sp Ω ⟶ Y) (σ : sp Ω ⟶ sp E), y ≫ pY = σ ≫ gen O E → ∃ x, x ≫ π = y
def DegGen : Prop :=
  ∀ (E : Type) [Field E] (Γ : Type) [Group Γ] (X : G3.Tower (Sp E) Γ) (O : Type) [CommRing O] [Algebra O E] (K₀ K₁ : Subgroup Γ) (i : X.ι)
    (Y Y' : Scheme.{0}) (pY : Y ⟶ Spec (CommRingCat.of O)) (π' : X.Z i ⟶ Y') (s : Y' ⟶ Y), K₁ ≤ K₀ →
    IsQuot X O K₀ i pY (π' ≫ s) → IsQuot X O K₁ i (s ≫ pY) π' →
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : sp Ω ⟶ Y) (σ : sp Ω ⟶ sp E), y ≫ pY = σ ≫ gen O E →
      Nat.card {y' : sp Ω ⟶ Y' // y' ≫ s = y} = K₁.relIndex K₀
def FEtExt : Prop :=
  ∀ (O E : Type) [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E] (Y Y' : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of O)) (s : Y' ⟶ Y) (d : ℕ), Flat pY → IsFinite s → Etale s →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : sp Ω ⟶ Y) (σ : sp Ω ⟶ sp E), y ≫ pY = σ ≫ gen O E →
      Nat.card {y' : sp Ω ⟶ Y' // y' ≫ s = y} = d) → FEt s d
def SigmaFEt : Prop :=
  ∀ (Y Y' : Scheme.{0}) (s : Y' ⟶ Y) (d : ℕ) (I : Type) [Finite I], FEt s d → FEt (Sigma.desc fun _ : I => s) (Nat.card I * d)
def LiesAbs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [Algebra ℚ E] (gb : GBase D.toG E) (k : ℕ)
    (T : KS L gb k) (N : Lv p) (J A : Type) [Field A] (g : J → Mem L N) (θ : J → A) (O : Type) [CommRing O] [Algebra O E]
    (C : Cover (T.tower N g) θ O) (j : J) (K₀ K₁ : Subgroup G.GAf) (Y' : Scheme.{0}) (π' : T.X.Z (T.lev (g j).M) ⟶ Y') (s : Y' ⟶ C.Y) (d : ℕ),
    K₁ ≤ K₀ → L.KN N.1 ≤ K₀ → IsQuot T.X O K₀ (T.lev (g j).M) C.p (π' ≫ s) → IsQuot T.X O K₁ (T.lev (g j).M) (s ≫ C.p) π' →
    (∀ a b, T.X.tr (T.lev (g j).M) (T.lev N) 1 a b ≫ C.π = π' ≫ s) → FEt s d →
    (∀ u ∈ K₀, ∃ a ∈ (g j).K, a ∈ K₀ ∧ a⁻¹ * u ∈ K₁) →
    (∀ x ∈ (g j).K, ∃ t : Y' ⟶ C.Y, t ≫ C.p = s ≫ C.p ∧
      ∀ a b, π' ≫ t = T.X.tr (T.lev (g j).M) (T.lev N) ((g j).h * x) a b ≫ C.π) →
    ∃ (Z : Scheme.{0}) (s' t' : Z ⟶ C.Y) (d' m : ℕ), FEt s' d' ∧ t' ≫ C.p = s' ≫ C.p ∧ C.Lies j s' t' m
def LiftLev : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), D.m = 1 → ∀ (q : ℕ) (r : ℤ) (𝔴 𝔞 : Ideal (𝓞 D.F)) (N₀ : ℕ),
    AtPrime D q r 𝔴 → (∃ e : ℕ, uId D q r ^ e ≤ 𝔞) → N₀.Coprime q → ∀ gg : LevGrp D 𝔞 1, ∃ u ∈ L.KN N₀,
      ∀ x y : D.La, gg ((wSub D 𝔞 1).mkQ x) = (wSub D 𝔞 1).mkQ y → L.actG u (inAf D x) - inAf D y ∈ idHat D 𝔞
def NormExt : Prop :=
  ∀ (U S Y B : Scheme.{0}) (i : U ⟶ S) (f : S ⟶ B) (g : Y ⟶ B) (y : U ⟶ Y), IsOpenImmersion i → IsDominant i → IsLocallyNoetherian S →
    (∀ x : S, IsDomain (S.presheaf.stalk x)) → (∀ x : S, IsIntegrallyClosed (S.presheaf.stalk x)) → IsFinite g → y ≫ g = i ≫ f →
    ∃ y' : S ⟶ Y, i ≫ y' = y ∧ y' ≫ g = f
end UpperTheory.Gal.FiniteEtaleModels


