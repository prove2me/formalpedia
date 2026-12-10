-- Prove2me | Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValidGaugeImpliesValid
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValidGaugeImpliesValid
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T14:33:44.232528+00:00
-- url     : https://prove2.me/theorems/8b9bf7dc-5cc7-5af5-afe2-76cd5c57d2d6
-- title:
--   Valid Gauge Implies Valid
-- statement:
--   Definitions and structural lemmas for Valid Gauge Implies Valid, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValidGaugeImpliesValid.lean

import Mathlib
import Definitions.hex_25.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RosLevel
import Definitions.hex_c3.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_PreUniformization
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratingFramesComplete
import Definitions.hex_12.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesGeneratingAtPointStatement
import Definitions.hex_d9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetEvaluationPowerSeriesStatement
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_d0.hex_90.Thm_GlobalTheory_isSemiAbelian_of_isGt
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
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR (pGl fGl)
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.FormalPoint GlobalTheory.AdicColimit
open GlobalTheory.TorusInvariance (wVal)
open GlobalTheory.EndRosati (push)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RayEv.Transport
open GlobalTheory.TorusModel
def rat {X X' Y Z : Scheme.{0}} {L : LB X'} {M : LB X} {ψ' : Y ⟶ X'} {ψ : Y ⟶ X} (g' : Frame L ψ') (g : Frame M ψ)
    (r : Z ⟶ Y) (z : Z) (JM : (Z ⟶ X) → M.ι) (JL : (Z ⟶ X') → L.ι) : (Z.presheaf.stalk z)ˣ :=
  val g r z JM * (val g' r z JL)⁻¹
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
  {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] (U : UnifPre (maximalIdeal R) D A G)
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X] {oa : D.toPre.OAct O} (Y : Ray oa)
def Near {Z : Over (Sp R)} (x : Z ⟶ Y.H) (x' : Z ⟶ G) : Prop :=
  ∃ (T : Over (Sp R)) (_ : IsFinite T.hom) (k : Z ⟶ T) (w : T ⟶ Y.H) (w' : T ⟶ G),
    IsPointOf U (Y.Φ T w) w' ∧ k ≫ w = x ∧ k ≫ w' = x'
def Tr {Z : Over (Sp R)} (x : Z ⟶ Y.H) (x' : Z ⟶ G) {b' : Z.left ⟶ G.left} {b : Z.left ⟶ D.toPre.P.A.left}
    (e' : Frame U.LG.L b') (e : Frame D.toPre.P.L b) : Prop :=
  ∃ (T : Over (Sp R)) (_ : IsFinite T.hom) (k : Z ⟶ T) (w : T ⟶ Y.H) (w' : T ⟶ G) (c : T.left ⟶ D.toPre.P.A.left)
    (g' : Frame U.LG.L w'.left) (g : Frame D.toPre.P.L c),
    IsPointOf U (Y.Φ T w) w' ∧ k ≫ w = x ∧ k ≫ w' = x' ∧ c = (w ≫ Y.q).left ∧ g'.IsGen ∧ g.IsGen ∧
    FrRel U w'.left c g' g ∧ ∀ (Z' : Scheme.{0}) (r : Z' ⟶ Z.left) (z : Z') (JM) (JL), Good D.toPre.P.L z JM →
      Good U.LG.L z JL → rat e' e r z JM JL = rat g' g (r ≫ k.left) z JM JL
variable {U Y}
instance : IsSeparated Y.H.hom := (isSemiAbelian_of_isGt _ _ _ Y.isGt).separated
instance : Smooth Y.H.hom := (isSemiAbelian_of_isGt _ _ _ Y.isGt).smooth
variable [IsNoetherianRing R] [hc : IsAdicComplete (maximalIdeal R) R]
variable (U Y) in

def Loc {Z : Over (Sp R)} (x : Z ⟶ Y.H) (x' : Z ⟶ G) (e' : Frame U.LG.L x'.left)
    (e : Frame D.toPre.P.L (x ≫ Y.q).left) : Prop :=
  ∃ (W : Type) (_ : CommRing W) (_ : IsLocalRing W) (_ : Algebra R W) (_ : Module.Finite R W)
    (k : Z ⟶ Over.mk (spMap (algebraMap R W))) (w : Over.mk (spMap (algebraMap R W)) ⟶ Y.H)
    (w' : Over.mk (spMap (algebraMap R W)) ⟶ G) (g' : Frame U.LG.L w'.left) (g : Frame D.toPre.P.L (w ≫ Y.q).left)
    (ρ : Γ(Z.left, ⊤)ˣ), IsPointOf U (Y.Φ _ w) w' ∧ k ≫ w = x ∧ k ≫ w' = x' ∧ g'.IsGen ∧ g.IsGen ∧
    FrRel U w'.left (w ≫ Y.q).left g' g ∧
    (∀ (Z' : Scheme.{0}) (r : Z' ⟶ Z.left) (z : Z') (J), Good U.LG.L z J →
      val e' r z J = gm r z ⊤ ρ * val g' (r ≫ k.left) z J) ∧
    ∀ (Z' : Scheme.{0}) (r : Z' ⟶ Z.left) (z : Z') (J), Good D.toPre.P.L z J →
      val e r z J = gm r z ⊤ ρ * val g (r ≫ k.left) z J
section Loc
variable {Z : Over (Sp R)} {x : Z ⟶ Y.H} {x' : Z ⟶ G} {e' : Frame U.LG.L x'.left}
  {e : Frame D.toPre.P.L (x ≫ Y.q).left} (h : Loc U Y x x' e' e)
include h
end Loc
open NumberField
open Formalism.MainNotions.DIV.Cons (SCF intO)
end GlobalTheory.RayEv.Transport


