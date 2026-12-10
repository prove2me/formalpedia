-- Prove2me | Definitions.hex_cb.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRatioSer
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRatioSer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T15:49:14.50347+00:00
-- url     : https://prove2.me/theorems/cb5a1ab4-beeb-5fab-be4d-d75e5c6c0056
-- title:
--   Is Ratio Ser
-- statement:
--   Definitions and structural lemmas for Is Ratio Ser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRatioSer.lean

import Mathlib
import Definitions.hex_57.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRigFr
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBilRatio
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
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.RayHoriz GlobalTheory.RayRos
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RayRosEx
section Series
variable {S : Type} [CommRing S] {ρ : Type}
def ser3 (M : Fin 2 → Fin 3 → S) (F : MvPowerSeries (Fin 2 × ρ) S) : MvPowerSeries (Fin 3 × ρ) S :=
  MvPowerSeries.subst
    (fun p : Fin 2 × ρ => ∑ i : Fin 3, MvPowerSeries.C (M p.1 i) * MvPowerSeries.X (i, p.2)) F
def LawL (F : MvPowerSeries (Fin 2 × ρ) S) : Prop :=
  ser3 ![![1, 1, 0], ![0, 0, 1]] F = ser3 ![![1, 0, 0], ![0, 0, 1]] F * ser3 ![![0, 1, 0], ![0, 0, 1]] F
def LawR (F : MvPowerSeries (Fin 2 × ρ) S) : Prop :=
  ser3 ![![1, 0, 0], ![0, 1, 1]] F = ser3 ![![1, 0, 0], ![0, 1, 0]] F * ser3 ![![1, 0, 0], ![0, 0, 1]] F
end Series
section Ratio
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] {S : Type} [CommRing S] (x0 : Sp S ⟶ X)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (L : LB G.left) {O : Type} [CommRing O]
def IsRatioSer (bar : O → O) (ch : ρ → O →+* S) {x : ∀ m, overAt x0 (Jet S ρ m) ⟶ G} (e : Fr x0 L x) (c : O)
    {φ : Fin 6 → ((G ⊗ G).left ⟶ G.left)} (w : LB.Gen (LB.LinComb L φ rosatiε))
    (F : MvPowerSeries (Fin 2 × ρ) S) : Prop :=
  ∀ m y J, Good L y J → (val w (pt2 x0 x m).left y J).val * gs (𝟙 _) y ⊤ (toΓ _ (psJet m F)) =
    (ratio6 x0 L bar ch e c m y J).val
end Ratio
end GlobalTheory.RayRosEx


