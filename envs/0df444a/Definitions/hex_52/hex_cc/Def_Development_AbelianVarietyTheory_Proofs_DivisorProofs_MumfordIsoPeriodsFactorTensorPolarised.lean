-- Prove2me | Definitions.hex_52.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordIsoPeriodsFactorTensorPolarised
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordIsoPeriodsFactorTensorPolarised
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:16:52.687813+00:00
-- url     : https://prove2.me/theorems/52cc3a8c-233d-5700-b38b-a62c5c5b141b
-- title:
--   Mumford Iso Periods Factor Tensor Polarised
-- statement:
--   Definitions and structural lemmas for Mumford Iso Periods Factor Tensor Polarised, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordIsoPeriodsFactorTensorPolarised.lean

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgIdemBinv
import Definitions.hex_59.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamPtsPull
import Definitions.hex_c8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinCombPullbackTransportIsoWithValues
import Definitions.hex_61.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoCompLinCombGenerator
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeStepGeneratorTensorPowerPairs
import Definitions.hex_e1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaValueProductFormulaDegeneration
import Definitions.hex_97.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoGluedFromLinCombPullback
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
namespace GlobalTheory.Mum.PolPair
section Has
variable {X Y Z : Scheme.{0}} (L : LB X) {N : Type} (r : N → (Z ⟶ Y))
def Has (F : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U)
    (v : N → ∀ z : Z, ((Z ⟶ X) → L.ι) → (Z.presheaf.stalk z)ˣ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (t : LB.Gen (LB.LinComb L φ ε)), t.IsGen ∧
    (∀ (U : Type) [CommGroup U] (h : (Y ⟶ X) → U), ∏ k, h (φ k) ^ ε k = F U h) ∧
    ∀ i z J, Good L z J → val t (r i) z J = v i z J
variable {L r}
end Has
section Comb
variable {R : Type} [CommRing R] [IsDomain R] (Q : Data R)
def lamF {S : Scheme.{0}} {B T : Over S} [GrpObj B] (x y : T ⟶ B) (U : Type) [CommGroup U]
    (h : (T.left ⟶ B.left) → U) : U :=
  h (x * y).left * (h x.left)⁻¹ * (h y.left)⁻¹ * h (1 : T ⟶ B).left
abbrev pt (p : Q.X × Q.X) : (TK R).left ⟶ (G2 Q.B).left :=
  (lift (toUnit (TK R) ≫ Q.c p.1) (toUnit (TK R) ≫ Q.c p.2) : TK R ⟶ G2 Q.B).left
end Comb
end GlobalTheory.Mum.PolPair
namespace GlobalTheory.Mum.PolPair
abbrev cQ {R : Type} [CommRing R] [IsDomain R] (Q : Data R) (a : Q.X) : TK R ⟶ Q.B := toUnit (TK R) ≫ Q.c a
end GlobalTheory.Mum.PolPair
namespace GlobalTheory.Mum.PolPair
end GlobalTheory.Mum.PolPair


