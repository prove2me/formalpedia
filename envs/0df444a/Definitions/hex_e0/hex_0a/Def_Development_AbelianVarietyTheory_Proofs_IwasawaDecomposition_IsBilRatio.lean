-- Prove2me | Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBilRatio
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBilRatio
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T13:46:57.318786+00:00
-- url     : https://prove2.me/theorems/e00a26bb-a11b-54fc-a6b2-a30a5a045061
-- title:
--   Is Bil Ratio
-- statement:
--   Definitions and structural lemmas for Is Bil Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsBilRatio.lean

import Mathlib
import Definitions.hex_57.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRigFr
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_ff.hex_01.Thm_GlobalTheory_QuadDeriv_quad
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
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
import Theorems.hex_30.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_pt2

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.RayHoriz
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RayRos
section Series
variable {S : Type} [CommRing S] {ρ κ : Type}
def bil [Fintype ρ] (A : ρ → ρ → S) : MvPowerSeries (Fin 2 × ρ) S :=
  ∑ r, ∑ s, MvPowerSeries.C (A r s) * MvPowerSeries.X ((0 : Fin 2), r) * MvPowerSeries.X ((1 : Fin 2), s)
def quad [Fintype ρ] (B : ρ → ρ → S) : MvPowerSeries ρ S :=
  ∑ r, ∑ s, MvPowerSeries.C (B r s) * MvPowerSeries.X r * MvPowerSeries.X s
def qexp [Algebra ℚ S] (q : MvPowerSeries κ S) : MvPowerSeries κ S :=
  PowerSeries.subst q (PowerSeries.exp S)
end Series
section Ratio
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] {S : Type} [CommRing S] (x0 : Sp S ⟶ X)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (L : LB G.left) {O : Type} [CommRing O]
def ratio6 (bar : O → O) (ch : ρ → O →+* S) {x : ∀ m, overAt x0 (Jet S ρ m) ⟶ G} (e : Fr x0 L x) (c : O) (m : ℕ)
    (y : (overAt x0 (Jet S (Fin 2 × ρ) m)).left)
    (J : ((overAt x0 (Jet S (Fin 2 × ρ) m)).left ⟶ G.left) → L.ι) :
    ((overAt x0 (Jet S (Fin 2 × ρ) m)).left.presheaf.stalk y)ˣ :=
  ev x0 L e ![fun r => ch r c, fun _ => 1] m y J * (ev x0 L e ![fun r => ch r c, fun _ => 0] m y J)⁻¹ *
    (ev x0 L e ![fun _ => 0, fun _ => 1] m y J)⁻¹ * (ev x0 L e ![fun _ => 1, fun r => ch r (bar c)] m y J)⁻¹ *
    ev x0 L e ![fun _ => 1, fun _ => 0] m y J * ev x0 L e ![fun _ => 0, fun r => ch r (bar c)] m y J
def IsBilRatio [Algebra ℚ S] (a : OAct O G) (bar : O → O) (ch : ρ → O →+* S) (x : ∀ m, overAt x0 (Jet S ρ m) ⟶ G)
    (e : Fr x0 L x) (c : O) (A : ρ → ρ → S)
    (w : LB.Gen (LB.LinComb L (rosatiφ G (a.act c) (a.act (bar c))) rosatiε)) : Prop :=
  w.IsGen ∧ (∀ y J, Good L y J → val w (zero2 G) y J = 1) ∧
    ∀ m y J, Good L y J → (val w (pt2 x0 x m).left y J).val * gs (𝟙 _) y ⊤ (toΓ _ (psJet m (qexp (bil A)))) =
      (ratio6 x0 L bar ch e c m y J).val
end Ratio
end GlobalTheory.RayRos


