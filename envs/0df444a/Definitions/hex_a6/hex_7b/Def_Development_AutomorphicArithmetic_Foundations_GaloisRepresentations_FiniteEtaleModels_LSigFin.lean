-- Prove2me | Definitions.hex_a6.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LSigFin
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LSigFin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:05:46.53255+00:00
-- url     : https://prove2.me/theorems/a67bf06c-e7e8-555f-a4d1-a4df28892f7b
-- title:
--   LSig Fin
-- statement:
--   Definitions and structural lemmas for LSig Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/LSigFin.lean

import Mathlib
import Definitions.hex_59.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_IsQuotTriv
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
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
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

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
def LGrp : Prop :=
  ∀ (Γ : Type) [Group Γ] (K K₀ K₁ KN KM : Subgroup Γ), KM ≤ KN → KN ≤ K → KN ≤ K₀ → KM ≤ K₁ → K₁ ≤ K₀ →
    (∀ u ∈ K₀, ∀ v ∈ KM, u * v * u⁻¹ ∈ KM) → (∀ u ∈ K₀, ∃ a ∈ K, a ∈ K₀ ∧ a⁻¹ * u ∈ K₁) → ∀ b₀ ∈ K, ∀ u ∈ K₀,
    Nat.card {cn : (K ⧸ KN.subgroupOf K) × (KN ⧸ KM.subgroupOf KN) //
      b₀⁻¹ * (cn.1.out : Γ) * (cn.2.out : Γ) * u⁻¹ ∈ K₁} = KM.relIndex (K ⊓ K₁)
def LPts : Prop :=
  ∀ (E : Type) [Field E] (Γ : Type) [Group Γ] (X : G3.Tower (Sp E) Γ) (O : Type) [CommRing O] [Algebra O E] (K K₀ K₁ KN : Subgroup Γ)
    (M N : X.ι) (Y Y' : Scheme.{0}) (pY : Y ⟶ Spec (CommRingCat.of O)) (π : X.Z N ⟶ Y) (π' : X.Z M ⟶ Y') (s : Y' ⟶ Y) (a b : _),
    X.K N = KN → KN ≤ K → KN ≤ K₀ → K₁ ≤ K₀ → π ≫ pY = X.q N ≫ gen O E →
    IsQuot X O K₀ M pY (π' ≫ s) → IsQuot X O K₁ M (s ≫ pY) π' → X.tr M N 1 a b ≫ π = π' ≫ s →
    (∀ u ∈ K₀, ∃ a ∈ K, a ∈ K₀ ∧ a⁻¹ * u ∈ K₁) → ∀ b₀ ∈ K,
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : sp Ω ⟶ X.Z N) (y' : sp Ω ⟶ Y'), y' ≫ s = z ≫ π →
      Nat.card {cx : (K ⧸ KN.subgroupOf K) × (sp Ω ⟶ X.Z M) // cx.2 ≫ X.tr M N 1 a b = z ∧ b₀⁻¹ * (cx.1.out : Γ) ∈ K₀ ∧
        ∀ a' b', cx.2 ≫ X.tr M M (b₀⁻¹ * (cx.1.out : Γ)) a' b' ≫ π' = y'} = (X.K M).relIndex (K ⊓ K₁)
def LSigPt : Prop :=
  ∀ (I : Type) (W : Scheme.{0}) (Ω : Type) [Field Ω],
    Function.Bijective fun x : I × (sp Ω ⟶ W) => x.2 ≫ Sigma.ι (fun _ : I => W) x.1
def LSigFin : Prop :=
  ∀ (I : Type) [Finite I] (W Z : Scheme.{0}) (f : W ⟶ Z), IsFinite f → Etale f →
    IsFinite (Sigma.desc fun _ : I => f) ∧ Etale (Sigma.desc fun _ : I => f)
def LCount : Prop :=
  ∀ (I B : Type) [Finite I] [Finite B] (W Z Y Y' : Scheme.{0}) (cls : I → B) (f : W ⟶ Z) (kc : I → (W ⟶ Y')) (π : Z ⟶ Y) (s : Y' ⟶ Y) (m : ℕ),
    IsFinite f → Etale f → IsFinite s → Etale s →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : sp Ω ⟶ Z) (b : B) (y' : sp Ω ⟶ Y'), y' ≫ s = z ≫ π →
      Nat.card {cx : I × (sp Ω ⟶ W) // cx.2 ≫ f = z ∧ cls cx.1 = b ∧ cx.2 ≫ kc cx.1 = y'} = m) →
    ∀ h : (Sigma.desc fun _ : I => f) ≫ π = (Sigma.desc fun c : I => kc c ≫ Sigma.ι (fun _ : B => Y') (cls c)) ≫ Sigma.desc fun _ : B => s,
      FEt (pullback.lift _ _ h) m
def LIdx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (N : ℕ), 0 < N → (L.KN N).relIndex (L.KN 1) ≠ 0
end UpperTheory.Gal.FiniteEtaleModels


