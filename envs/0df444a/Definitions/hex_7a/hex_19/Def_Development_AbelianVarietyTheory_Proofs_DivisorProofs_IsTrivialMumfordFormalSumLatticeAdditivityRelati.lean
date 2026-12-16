-- Prove2me | Definitions.hex_7a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTrivialMumfordFormalSumLatticeAdditivityRelati
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTrivialMumfordFormalSumLatticeAdditivityRelati
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:16:53.734879+00:00
-- url     : https://prove2.me/theorems/7a199c36-43c0-58e9-b0aa-f98ecbfb533a
-- title:
--   Is Trivial Mumford Formal Sum Lattice Additivity Relati
-- statement:
--   Definitions and structural lemmas for Is Trivial Mumford Formal Sum Lattice Additivity Relati, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTrivialMumfordFormalSumLatticeAdditivityRelati.lean

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgIdemBinv
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_33.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialCubicalThetaFinsuppTensor
import Definitions.hex_6e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedGeneratorUniqueGlobalFunctionsBase
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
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
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_30.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_pt2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
section Formal
variable {r : ℕ}
abbrev PVec (r : ℕ) := Vec r × Vec r
def flat : (PVec r →₀ ℤ) →+ (Vec r →₀ ℤ) :=
  Finsupp.liftAddHom fun p => zmultiplesHom (Vec r →₀ ℤ) (lam p.1 p.2)
def rel1 (u u' v : Vec r) : PVec r →₀ ℤ :=
  Finsupp.single (u + u', v) 1 - Finsupp.single (u, v) 1 - Finsupp.single (u', v) 1
def rel2 (u v : Vec r) : PVec r →₀ ℤ :=
  Finsupp.single (u, v) 1 - Finsupp.single (v, u) 1
def sigP (W A A' : Matrix (Fin r) (Fin r) ℤ) : PVec r →₀ ℤ :=
  ∑ a : Fin 6, ∑ i, ∑ j, (rosatiε a * W i j) • Finsupp.single (rosVec A A' a i, rosVec A A' a j) 1
def rels (r : ℕ) : Set (PVec r →₀ ℤ) :=
  Set.range (fun p : Vec r × Vec r × Vec r => rel1 p.1 p.2.1 p.2.2) ∪ Set.range (fun p : Vec r × Vec r => rel2 p.1 p.2)
end Formal
section Maps
variable {S : Scheme.{0}} {A B : Over S} [GrpObj B] [IsCommMonObj B] {r : ℕ}
def vecHom (pr : Fin r → (A ⟶ B)) (v : Vec r) : A ⊗ A ⟶ B :=
  (∏ k, (fst A A ≫ pr k) ^ v (Sum.inl k)) * ∏ k, (snd A A ≫ pr k) ^ v (Sum.inr k)
end Maps
def vecLat {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {r : ℕ} (xe : X' ≃+ (Fin r → X)) (v : Vec r)
    (y y' : X') : X :=
  ∑ k, v (Sum.inl k) • xe y k + ∑ k, v (Sum.inr k) • xe y' k
variable {R : Type} [CommRing R] [IsDomain R] {r : ℕ}
def Triv (Q : Data R) (D' : DegPre R) (pr : Fin r → (D'.P.A ⟶ Q.B)) (c : Vec r →₀ ℤ)
    (V : (z : (TK R).left) → (((TK R).left ⟶ Q.B.left) → Q.M.L.ι) → D'.X → D'.X →
      ((TK R).left.presheaf.stalk z)ˣ) : Prop :=
  ∃ Ξ : LB.Gen (LB.LinComb Q.M.L (fun v : c.support => (vecHom pr v.1).left) (fun v => c v.1)), Ξ.IsGen ∧
    (∀ (z : (𝟙_ (Over (Spec (CommRingCat.of R)))).left) J, Good Q.M.L z J → val Ξ (zero2 D'.P.A) z J = 1) ∧
    ∀ (z : (TK R).left) J, Good Q.M.L z J → ∀ y y' : D'.X, val Ξ (D'.pt2 y y') z J = V z J y y'
def tv (Q : Data R) {X' : Type} [AddCommGroup X'] (xe : X' ≃+ (Fin r → Q.X)) (n : PVec r →₀ ℤ) (z : (TK R).left)
    (J : ((TK R).left ⟶ Q.B.left) → Q.M.L.ι) (y y' : X') : ((TK R).left.presheaf.stalk z)ˣ :=
  n.prod fun p k => val (Q.tau (vecLat xe p.1 y y') (vecLat xe p.2 y y')) (𝟙 _) z J ^ (-k)
end GlobalTheory.Mum.PolTens
noncomputable section
namespace GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
variable {R : Type} [CommRing R] [IsDomain R] {r : ℕ}
section Maps
variable {S : Scheme.{0}} {A B : Over S} [GrpObj B] [IsCommMonObj B]
end Maps
end GlobalTheory.Mum.PolTens
namespace GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
variable {R : Type} [CommRing R] [IsDomain R] {r : ℕ}
variable (Q : Data R) (D' : DegPre R) (pr : Fin r → (D'.P.A ⟶ Q.B))
variable {Q D' pr}
end GlobalTheory.Mum.PolTens
namespace GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
variable {R : Type} [CommRing R] [IsDomain R] {r : ℕ} {Q : Data R} {D' : DegPre R} {pr : Fin r → (D'.P.A ⟶ Q.B)}
section TV
variable (Q) {X' : Type} [AddCommGroup X'] (xe : X' ≃+ (Fin r → Q.X))
end TV
variable (xe : D'.X ≃+ (Fin r → Q.X)) (hpr : ∀ i, IsMonHom (pr i)) (hc : ∀ z i, D'.c z ≫ pr i = Q.c (xe z i))
include hpr hc
end GlobalTheory.Mum.PolTens
namespace GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
variable {R : Type} [CommRing R] [IsDomain R] {r : ℕ} {Q : Data R} {D' : DegPre R} {pr : Fin r → (D'.P.A ⟶ Q.B)}
  (hl : IsLimit (Fan.mk D'.P.A pr))
end GlobalTheory.Mum.PolTens
namespace GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
variable {R : Type} [CommRing R] [IsDomain R] {r : ℕ} {Q : Data R} {D' : DegPre R} {pr : Fin r → (D'.P.A ⟶ Q.B)}
  (hl : IsLimit (Fan.mk D'.P.A pr))
def lamV (u v : Vec r) : Fin 4 → Vec r := ![u + v, u, v, 0]
end GlobalTheory.Mum.PolTens
namespace GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
variable {R : Type} [CommRing R] [IsDomain R] {r : ℕ}
section Lat
variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (xe : X' ≃+ (Fin r → X)) (y y' : X')
end Lat
end GlobalTheory.Mum.PolTens
namespace GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
end GlobalTheory.Mum.PolTens
namespace GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
variable {R : Type} [CommRing R] [IsDomain R] {r : ℕ} {Q : Data R} {D' : DegPre R} {pr : Fin r → (D'.P.A ⟶ Q.B)}
end GlobalTheory.Mum.PolTens


