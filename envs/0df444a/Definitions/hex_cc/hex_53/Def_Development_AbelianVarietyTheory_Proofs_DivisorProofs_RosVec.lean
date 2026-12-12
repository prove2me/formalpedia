-- Prove2me | Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T08:59:57.96702+00:00
-- url     : https://prove2.me/theorems/cc53dac1-5217-530f-a41d-08c3e419be0c
-- title:
--   Ros Vec
-- statement:
--   Definitions and structural lemmas for Ros Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosVec.lean

import Mathlib
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfMulComp
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointBalancedPowerLift
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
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
import Theorems.hex_30.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_pt2
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.Mum
namespace GlobalTheory.TensBal
abbrev Vec (r : ℕ) := Fin r ⊕ Fin r → ℤ
section Formal
variable {r : ℕ}
def lam (u v : Vec r) : Vec r →₀ ℤ :=
  Finsupp.single (u + v) 1 - Finsupp.single u 1 - Finsupp.single v 1 + Finsupp.single 0 1
def theta (a b c : Vec r) : Vec r →₀ ℤ :=
  Finsupp.single (a + b + c) 1 - Finsupp.single (a + b) 1 - Finsupp.single (a + c) 1 - Finsupp.single (b + c) 1 +
    Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 - Finsupp.single 0 1
def xv (i : Fin r) : Vec r := Sum.elim (Pi.single i 1) 0
def zv (i : Fin r) : Vec r := Sum.elim 0 (Pi.single i 1)
def axv (A : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) : Vec r := Sum.elim (fun l => A i l) 0
def azv (A' : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) : Vec r := Sum.elim 0 (fun l => A' i l)
def rosVec (A A' : Matrix (Fin r) (Fin r) ℤ) (a : Fin 6) (i : Fin r) : Vec r :=
  ![axv A i + zv i, axv A i, zv i, xv i + azv A' i, xv i, azv A' i] a
def sig (W A A' : Matrix (Fin r) (Fin r) ℤ) : Vec r →₀ ℤ :=
  ∑ a : Fin 6, ∑ i, ∑ j, (rosatiε a * W i j) • lam (rosVec A A' a i) (rosVec A A' a j)
end Formal
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
def vecHom (T : Tens D D' W) (v : Vec r) : D'.P.A ⊗ D'.P.A ⟶ D.P.A :=
  (∏ k, (fst D'.P.A D'.P.A ≫ T.pr k) ^ v (Sum.inl k)) * ∏ k, (snd D'.P.A D'.P.A ≫ T.pr k) ^ v (Sum.inr k)
def vecLat (T : Tens D D' W) (v : Vec r) (y y' : D'.X) : D.X :=
  ∑ k, v (Sum.inl k) • T.xe y k + ∑ k, v (Sum.inr k) • T.xe y' k
def isoV {X X' Z : Scheme.{0}} {M : LB X} {M' : LB X'} {K₀ : Type} [Fintype K₀] {ψ : K₀ → (X' ⟶ X)} {δ : K₀ → ℤ}
    (w : LB.Iso M' (LB.LinComb M ψ δ)) (z : Z) (J : (Z ⟶ X) → M.ι) (J' : (Z ⟶ X') → M'.ι) (χ : Z ⟶ X') :
    (Z.presheaf.stalk z)ˣ :=
  gm χ z _ (w.s (fun k => J (χ ≫ ψ k), J' χ))
def qv (T : Tens D D' W) (z : (TK R).left) (J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι) (χ : D'.X) :
    ((TK R).left.presheaf.stalk z)ˣ :=
  ∏ i, ∏ j, val (D.tau (T.xe χ i) (T.xe χ j)) (𝟙 _) z J ^ W i j
def rosLat (T : Tens D D' W) (A A' : Matrix (Fin r) (Fin r) ℤ) (y y' : D'.X) : Fin 6 → D'.X :=
  ![GlobalTheory.TensAct.latAct T A y + y', GlobalTheory.TensAct.latAct T A y, y', y + GlobalTheory.TensAct.latAct T A' y', y,
    GlobalTheory.TensAct.latAct T A' y']
def Triv (T : Tens D D' W) (c : Vec r →₀ ℤ) : Prop :=
  ∃ Ξ : LB.Gen (LB.LinComb D.P.L (fun v : c.support => (vecHom T v.1).left) (fun v => c v.1)), Ξ.IsGen ∧
    (∀ (z : (𝟙_ (Over (Spec (CommRingCat.of R)))).left) J, Good D.P.L z J → val Ξ (zero2 D'.P.A) z J = 1) ∧
    ∀ (z : (TK R).left) J, Good D.P.L z J → ∀ y y' : D'.X,
      val Ξ (D'.pt2 y y') z J = ∏ v ∈ c.support, val (D.psi (vecLat T v y y')) (𝟙 _) z J ^ (-(c v))
end GlobalTheory.TensBal


