-- Prove2me | Definitions.hex_f1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationDataPsiEven
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationDataPsiEven
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:40:25.194124+00:00
-- url     : https://prove2.me/theorems/f16dadea-52db-5e81-b25b-a1bfd3195304
-- title:
--   Tensor Degeneration Data Psi Even
-- statement:
--   Definitions and structural lemmas for Tensor Degeneration Data Psi Even, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDegenerationDataPsiEven.lean

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_30.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiIsEven
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.PolTensEven
open TopologicalSpace GlobalTheory.TensEven
section Gen
variable {X X' Y Y₀ : Scheme.{0}} {M : LB X} {M' : LB X'} {P : Type} [Fintype P] {pr : P → (X' ⟶ X)} {εp : P → ℤ}
  {K : Type} [Fintype K] {Q : Type} [Fintype Q] {P₂ : Type} [Fintype P₂]
def wG (φ' : K → (Y ⟶ X')) {φ : Q → (Y₀ ⟶ X)} (ρ : P₂ → (Y ⟶ Y₀)) (I : (Y ⟶ X) → M.ι) (jM : K → M'.ι) : Y.Opens :=
  LB.wchart (LB.LinComb M pr εp) φ' (fun a i => I (φ' a ≫ pr i)) ⊓ LB.wchart M' φ' jM ⊓
    LB.wchart M (fun q : P₂ × Q => ρ q.1 ≫ φ q.2) (fun q => I (ρ q.1 ≫ φ q.2))
def ratioG (w : LB.Iso M' (LB.LinComb M pr εp)) {φ' : K → (Y ⟶ X')} {ε : K → ℤ} {φ : Q → (Y₀ ⟶ X)} {δ : Q → ℤ}
    (ρ : P₂ → (Y ⟶ Y₀)) (ν : P₂ → ℤ) (t' : LB.Gen (LB.LinComb M' φ' ε)) (t : LB.Gen (LB.LinComb M φ δ))
    {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) (I : (Y ⟶ X) → M.ι) (jM : K → M'.ι) : (Z.presheaf.stalk z)ˣ :=
  (∏ a, bwE w (r ≫ φ' a) z (fun i => I (φ' a ≫ pr i)) (jM a) ^ ε a) * gm r z (LB.wchart M' φ' jM) (t'.s jM) *
    (∏ p, gm (r ≫ ρ p) z (LB.wchart M φ (fun k => I (ρ p ≫ φ k))) (t.s (fun k => I (ρ p ≫ φ k))) ^ ν p)⁻¹
end Gen
section Gen2
variable {X X' Y Y₀ : Scheme.{0}} {M : LB X} {M' : LB X'} {P : Type} [Fintype P] {pr : P → (X' ⟶ X)} {εp : P → ℤ}
  {K : Type} [Fintype K] {Q : Type} [Fintype Q] {P₂ : Type} [Fintype P₂]
end Gen2
section Gen3
variable {X X' Y Y₀ : Scheme.{0}} {M : LB X} {M' : LB X'} {P : Type} [Fintype P] {pr : P → (X' ⟶ X)} {εp : P → ℤ}
  {K : Type} [Fintype K] {Q : Type} [Fintype Q] {P₂ : Type} [Fintype P₂]
end Gen3
section Spec
variable {R : Type} [CommRing R] [IsDomain R] {Q : Data R} {D' : DegPre R} {r : ℕ}
def rhoC (pr : Fin r → (D'.P.A ⟶ Q.B)) : (Fin r × Fin r) × Fin 2 → (D'.P.A.left ⟶ (G3 Q.B).left) := fun q =>
  ![(lift (pr q.1.1) (lift (pr q.1.1)⁻¹ (pr q.1.2))).left, (lift (pr q.1.2) (lift (pr q.1.2)⁻¹ (pr q.1.1)⁻¹)).left] q.2
def nuC (W : Matrix (Fin r) (Fin r) ℤ) : (Fin r × Fin r) × Fin 2 → ℤ := fun q => ![W q.1.1 q.1.2, -W q.1.1 q.1.2] q.2
end Spec
section Spec2
variable {R : Type} [CommRing R] [IsDomain R] {Q : Data R} {D' : DegPre R} {r : ℕ}
end Spec2
section Spec3
variable {R : Type} [CommRing R] [IsDomain R] {Q : Data R} {D' : DegPre R} {r : ℕ}
end Spec3
section Main
variable {R : Type} [CommRing R] [IsDomain R]
end Main
end GlobalTheory.PolTensEven


