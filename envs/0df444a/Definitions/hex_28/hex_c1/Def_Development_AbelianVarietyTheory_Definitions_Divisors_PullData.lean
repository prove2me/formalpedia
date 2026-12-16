-- Prove2me | Definitions.hex_28.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullData
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_PullData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:39:21.429383+00:00
-- url     : https://prove2.me/theorems/28c1c1f8-f7cc-57e7-aa0d-caae565a9c99
-- title:
--   Pull Data
-- statement:
--   Definitions and structural lemmas for Pull Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PullData.lean

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
open GlobalTheory.PolDeg GlobalTheory.TChart
namespace GlobalTheory.Mum
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
def CanonOn (Q : Data R) (W : (Sp R).Opens) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (P : LB (G2 G).left) : Prop :=
  P.IsLB ∧ ∃ (D' : DegData R (maximalIdeal R)) (F : PFactor Q D'.toPre) (A' : PolAV (Sp (FractionRing R))) (G' : Over (Sp R))
    (_ : GrpObj G') (_ : IsCommMonObj G') (U' : Unif (maximalIdeal R) D' A' G') (oA : A'.OAct F.O) (oG : RingAct G' F.O)
    (inc : G ⟶ G') (pr : G' ⟶ G), (∀ y, PsiUnitOn D'.toPre y W) ∧ IsSemiAbelian G' ∧ U'.toUnifPre.OLinear F.O F.o oA oG ∧
      IsMonHom inc ∧ IsMonHom pr ∧ inc ≫ pr = 𝟙 G ∧ pr ≫ inc = oG.act F.e ∧
      LBIso P ((abelian₂ G' U'.LG.L).pull (lift (fst G G ≫ inc) (snd G G ≫ inc ≫ oG.act F.f) : G2 G ⟶ G2 G').left)
variable {Q : Data R} {W W' : (Sp R).Opens} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {P : LB (G2 G).left}
section Pull
variable {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V]
def PullData (Q : Data R) (θ : R →+* V) (Q' : Data V) (e : Q'.X ≃+ Q.X) : Prop :=
  ∃ (β : Q'.B.left ⟶ Q.B.left) (β₂ : (G2 Q'.B).left ⟶ (G2 Q.B).left)
    (w : LB.Iso (abelian₂ Q'.B Q'.M.L) ((abelian₂ Q.B Q.M.L).pull β₂)),
    IsGrpPullback Q'.B Q.B (spMap θ) β ∧ IsSquare β β₂ ∧ w.IsGen ∧
    (∀ a, (Q'.c a).left ≫ β = spMap θ ≫ (Q.c (e a)).left) ∧
    ∀ a b, ∃ (u : LB.Gen (LB.LinComb Q.M.L (lamPts (Q.c (e a)) (Q.c (e b))) negε)) (x y : R) (k : (FractionRing R)ˣ)
      (k' : (FractionRing V)ˣ), u.IsGen ∧ θ y ≠ 0 ∧
      (k : FractionRing R) * algebraMap R _ y = algebraMap R _ x ∧
      (k' : FractionRing V) * algebraMap V _ (θ y) = algebraMap V _ (θ x) ∧
      (∀ z J, Good Q.M.L z J → val (Q.tau (e a) (e b)) (𝟙 _) z J =
        gm (𝟙 (TK R).left) z ⊤ (unitOn k) * val u (toUnit (TK R)).left z J) ∧
      ∀ z J J', Good Q.M.L z J → Good Q'.M.L z J' → val (Q'.tau a b) (𝟙 _) z J' =
        gm (𝟙 (TK V).left) z ⊤ (unitOn k') *
          (lamVal w (lift (toUnit (TK V) ≫ Q'.c a) (toUnit (TK V) ≫ Q'.c b)).left z J J' *
            val u ((TK V).hom ≫ spMap θ) z J)
end Pull
end GlobalTheory.Mum


