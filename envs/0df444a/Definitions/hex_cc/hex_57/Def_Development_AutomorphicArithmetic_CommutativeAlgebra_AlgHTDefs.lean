-- Prove2me | Definitions.hex_cc.hex_57.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AlgHTDefs
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_AlgHTDefs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-11T06:40:21.096975+00:00
-- url     : https://prove2.me/theorems/cc579ca2-ed49-50ec-a3f6-fbed68ffa1bc
-- title:
--   Alg HTDefs
-- statement:
--   Definitions and structural lemmas for Alg HTDefs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AlgHTDefs.lean

import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES
noncomputable section
namespace UpperTheory.AlgHT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R]
abbrev th (V : Type) [CommRing V] [IsLocalRing V] (e : ℕ) :
    Sp (V ⧸ IsLocalRing.maximalIdeal V ^ (e + 1)) ⟶ Sp V :=
  Out.thick V (IsLocalRing.maximalIdeal V) e
abbrev thT (V : Type) [CommRing V] [IsLocalRing V] (e : ℕ) :
    Sp (V ⧸ IsLocalRing.maximalIdeal V ^ (e + 1)) ⟶ Sp (V ⧸ IsLocalRing.maximalIdeal V ^ (e + 1 + 1)) :=
  Out.thickTrans V (IsLocalRing.maximalIdeal V) e
structure Tow (b : Base D R) (N : ℕ) (V : Type) [CommRing V] [IsLocalRing V] (s : Sp V ⟶ Sp R) where

  σ : ∀ e : ℕ, Sp (V ⧸ IsLocalRing.maximalIdeal V ^ (e + 1)) ⟶ Sp R
  hσ : ∀ e, σ e = th V e ≫ s

  o : ∀ e : ℕ, Obj b N (σ e)

  m : ∀ e : ℕ, ObjMap (o e) (o (e + 1)) (thT V e)
variable {b : Base D R} {N : ℕ} {V : Type} [CommRing V] [IsLocalRing V] {s : Sp V ⟶ Sp R}
structure TowAb (t : Tow b N V s) where
  A : Over (Sp V)
  [grp : GrpObj A]
  [comm : IsCommMonObj A]
  ab : IsAbelianScheme A

  b : ∀ e, (t.o e).A.left ⟶ A.left
  cart : ∀ e, IsGrpPullback (t.o e).A A (th V e) (b e)
  tr : ∀ e, (t.m e).φ ≫ b (e + 1) = b e

  M : LB A.left
  isLBM : M.IsLB
  ample : Out.RelAmple A M
  Mi : ∀ e, LBIso ((t.o e).P.pull (lift (𝟙 (t.o e).A) (𝟙 (t.o e).A)).left) (M.pull (b e))
attribute [instance] TowAb.grp TowAb.comm
structure TowAlg (t : Tow b N V s) extends TowAb t where
  act : OActN D.O A
  act_b : ∀ e c, ((t.o e).act.act c).left ≫ b e = b e ≫ (act.act c).left
  P : LB (G2 A).left
  isLB : P.IsLB

  b₂ : ∀ e, (G2 (t.o e).A).left ⟶ (G2 A).left
  sq : ∀ e, IsSquare (b e) (b₂ e)
  pol : ∀ e, LBIso (t.o e).P (P.pull (b₂ e))
  eta : D.La → (𝟙_ (Over (Sp V)) ⟶ A)
  eta_b : ∀ e y, ((t.o e).eta y).left ≫ b e = th V e ≫ (eta y).left
end UpperTheory.AlgHT


