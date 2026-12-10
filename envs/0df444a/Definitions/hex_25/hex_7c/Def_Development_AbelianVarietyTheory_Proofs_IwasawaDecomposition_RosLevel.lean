-- Prove2me | Definitions.hex_25.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RosLevel
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RosLevel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T09:47:31.779664+00:00
-- url     : https://prove2.me/theorems/257cbb71-899a-5360-9f00-673c8f9b300d
-- title:
--   Ros Level
-- statement:
--   Definitions and structural lemmas for Ros Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RosLevel.lean

import Mathlib
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoeIntEmbEmbP
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_30.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocGenOfThickenings
import Definitions.hex_4a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAdicColimitOfIsFiniteNoetherian
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
abbrev Frame {X Y : Scheme.{0}} (L : LB X) (ψ : Y ⟶ X) : Type :=
  LB.Gen (LB.LinComb L (K := PUnit) (fun _ => ψ) fun _ => 1)
abbrev cocφ {X : Scheme.{0}} {G : Over X} [GrpObj G] {O : Type} [CommRing O] (a : OAct O G) (bar : O → O) (c : O) :
    Fin 4 → (G.left ⟶ G.left) :=
  ![(a.act (1 + c * bar c)).left, (a.act c).left, 𝟙 _, (a.act (c * bar c)).left]
abbrev cocε : Fin 4 → ℤ := ![1, -2, -1, -1]
section Defs
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))}
  {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
def Lies {T : Scheme.{0}} (x' : T ⟶ G.left) (b : T ⟶ D.toPre.P.A.left) : Prop :=
  ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ T) (y : Z ⟶ (thickObj R I e G).left),
    y ≫ fGl I G e = r ≫ x' → y ≫ pGl U e = r ≫ b
def FrRel {T : Scheme.{0}} (x' : T ⟶ G.left) (b : T ⟶ D.toPre.P.A.left) (g' : Frame U.LG.L x')
    (g : Frame D.toPre.P.L b) : Prop :=
  ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ T) (y : Z ⟶ (thickObj R I e G).left), y ≫ fGl I G e = r ≫ x' →
    ∀ (z : Z) (JM) (JL), Good D.toPre.P.L z JM → Good U.LG.L z JL →
      val g r z JM = wVal U e z JM JL y * val g' r z JL
def RosLevel (f g : G ⟶ G) (a b : D.toPre.P.A ⟶ D.toPre.P.A)
    (uG : LB.Gen (LB.LinComb U.LG.L (rosatiφ G f g) rosatiε))
    (uB : LB.Gen (LB.LinComb D.toPre.P.L (rosatiφ D.toPre.P.A a b) rosatiε)) : Prop :=
  ∀ (e : ℕ) (T : Over (Sp (R ⧸ I ^ (e + 1)))) (x y : T ⟶ thickObj R I e G) (z : T.left) (JM) (JL),
    Good D.toPre.P.L z JM → Good U.LG.L z JL →
      val uB (Z := T.left) (lift (push (U.gt e).pG x) (push (U.gt e).pG y)).left z JM =
        wVal U e z JM JL ((x ≫ (Over.pullback (thick R I e)).map f) * y).left *
          (wVal U e z JM JL (x ≫ (Over.pullback (thick R I e)).map f).left)⁻¹ * (wVal U e z JM JL y.left)⁻¹ *
          (wVal U e z JM JL (x * (y ≫ (Over.pullback (thick R I e)).map g)).left)⁻¹ * wVal U e z JM JL x.left *
          wVal U e z JM JL (y ≫ (Over.pullback (thick R I e)).map g).left *
          val uG (Z := T.left) (lift (push (fstG I e G) x) (push (fstG I e G) y)).left z JL
def CocLevel {O : Type} [CommRing O] (a : OAct O G) (b : OAct O D.toPre.P.A) (bar : O → O) (c : O)
    (βG : LB.Gen (LB.LinComb U.LG.L (cocφ a bar c) cocε))
    (βB : LB.Gen (LB.LinComb D.toPre.P.L (cocφ b bar c) cocε)) : Prop :=
  ∀ (e : ℕ) (Z : Scheme.{0}) (x : Z ⟶ G.left) (y : Fin 4 → (Z ⟶ (thickObj R I e G).left)),
    (∀ k, y k ≫ fGl I G e = x ≫ cocφ a bar c k) →
    ∀ (z : Z) (JM) (JL), Good D.toPre.P.L z JM → Good U.LG.L z JL →
      val βB (y 2 ≫ pGl U e) z JM = (∏ k, wVal U e z JM JL (y k) ^ cocε k) * val βG x z JL
end Defs
def RosSt : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (D : DegData R (maximalIdeal R))
    (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G]
    (U : UnifPre (maximalIdeal R) D A G), IsSemiAbelian G →
    ∀ (f g : G ⟶ G) [IsMonHom f] [IsMonHom g] (a b : D.toPre.P.A ⟶ D.toPre.P.A) [IsMonHom a] [IsMonHom b],
    (∀ e, (Over.pullback (thick R (maximalIdeal R) e)).map f ≫ (U.gt e).q =
      (U.gt e).q ≫ (Over.pullback (thick R (maximalIdeal R) e)).map a) →
    (∀ e, (Over.pullback (thick R (maximalIdeal R) e)).map g ≫ (U.gt e).q =
      (U.gt e).q ≫ (Over.pullback (thick R (maximalIdeal R) e)).map b) →
    ∀ (uG : LB.Gen (LB.LinComb U.LG.L (rosatiφ G f g) rosatiε))
      (uB : LB.Gen (LB.LinComb D.toPre.P.L (rosatiφ D.toPre.P.A a b) rosatiε)), uG.IsGen → uB.IsGen →
      LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ uG (zero2 G)) (LB.oneGen U.LG.L) →
      LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ uB (zero2 D.toPre.P.A)) (LB.oneGen D.toPre.P.L) →
      RosLevel U f g a b uG uB
end GlobalTheory.RayEv.Transport


