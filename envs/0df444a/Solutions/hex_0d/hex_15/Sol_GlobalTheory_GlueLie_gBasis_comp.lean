-- Prove2me | solution 1 for GlobalTheory.GlueLie.gBasis_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T14:18:31.279059+00:00
-- url     : https://prove2.me/submissions/6404876b-116c-4387-91e1-5b402c895672

import Mathlib
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_41.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAffineOpenGUInf
import Theorems.hex_6b.hex_07.Thm_GlobalTheory_GlueLie_liftPt_comp
import Theorems.hex_04.hex_82.Thm_GlobalTheory_GlueLie_gBasis_left
import Theorems.hex_ed.hex_33.Thm_GlobalTheory_Conv_ev_congr
import Theorems.hex_77.hex_ed.Thm_GlobalTheory_FlagMod_ev_congr
import Theorems.hex_d2.hex_22.Thm_GlobalTheory_FlagMod_lieBasis_left
import Theorems.hex_8d.hex_75.Thm_GlobalTheory_FlagMod_tan_ext_left
import Theorems.hex_b8.hex_15.Thm_GlobalTheory_SS_WtRat_ev_congr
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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.TorRef GlobalTheory.FlagMod GlobalTheory.Reg GlobalTheory.PolFin
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem)
open MonoidalCategory CartesianMonoidalCategory MonObj Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GlueLie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {A : Scheme.{0}} {G : Over A} [GrpObj G] [IsCommMonObj G] {f : Y.X ⟶ A} [IsOpenImmersion f]
  {F : Y.t.G.left ⟶ G.left} (hF : IsGrpPullback Y.t.G G f F) {S S' : Type} [CommRing S] [CommRing S']
namespace GlobalTheory.GlueLie
theorem _root_.solution (M : MChart Y) (x : Sp S ⟶ Y.X) (h : ⊤ ≤ (x ≫ f) ⁻¹ᵁ (f ''ᵁ M.U)) (h₀ : ⊤ ≤ x ⁻¹ᵁ M.U)
    (j : Fin M.n) : gBasis hF M (x ≫ f) h j = tanEquiv hF x (lieBasis M x h₀ j) := by
  apply tan_ext_left
  rw [gBasis_left]
  show _ = (tv (lieBasis M x h₀ j)).left ≫ F
  rw [lieBasis_left, ev_congr (liftPt_comp f M.U x h), Category.assoc]
end GlobalTheory.GlueLie
