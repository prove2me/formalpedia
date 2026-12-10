-- Prove2me | Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTrueWith
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTrueWith
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T14:07:41.048466+00:00
-- url     : https://prove2.me/theorems/46f0ac47-a0b8-5516-8b96-a49b24cc3c53
-- title:
--   Is True With
-- statement:
--   Definitions and structural lemmas for Is True With, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsTrueWith.lean

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_f7.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TrueColumnTupleTrivialEqOne
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_1c.hex_12.Thm_Formalism_FourierDecayAlt_P_S6x3_tw_eq
import Theorems.hex_1b.hex_17.Thm_Formalism_L2_Col_GFamS_PosH_good
import Theorems.hex_8c.hex_d7.Thm_Formalism_L2_Col_GFam_PosH_good
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_67.hex_6b.Thm_Formalism_L2_Forms_ColsExtraTiedS_lev_eq
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Core.Cls
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}
structure TruePt (K : Ctx) (w : ColW B f T) (Z : w.Lt) (O : Obj (w.D Z)) : Type 1 where

  isOver : K.Over B.toPre
  good : ∃ C5 c6 Cb : ℝ, K.Good C5 c6 Cb

  sc : O.L.sc = K.s
  wt : WtEq O.L K.a K.b
  val : Val K.C K.cD K.ch O.L
  canon : CanonInst O.Gx
  K_eq : O.K = K.C.GK
  cX_eq : O.cX = K.C.cX

  pin : ColPin w

  S : SelB O.ex
  std : TC.StdC w.I w.l Z S.cols
  stdLv : ∀ u, TC.StdLvC w.I w.l Z u (S.cols.forms u)
  stdDt : TC.StdDt w.I w.l Z S.full.1.base.dt
  cf_eq : S.cf = TC.cf w.I w.l Z
  xi_eq : S.tp.xi = w.I.xi
  tw_eq : O.ex.tw = w.tw Z
  lev_eq : O.ex.lev = S.full.1.base.lev0
  errX_eq : O.ex.errX = Formalism.L2.Herm.toErrXS S.full.1
  piG_eq : O.ex.errX.piG = w.px.piG
  piT_eq : O.ex.errX.piT = w.px.piT
  qp : TC.QpIs w.I O.X.Qp
  isRec : IsRecG K.s (w.D Z) O.gatT O.ex.cmp S.g.herm S.g.forms
  gpl : Formalism.L2.Herm.SymmetricGroupCompatibleAtPlaces (w.D Z) S.full.1.base.toHermColsCh S.full.1.g O.gatT
  stdKer : TC.StdKer w.I w.l Z S.ker
  stdRd : GlobalTheory.Pdv.StdRd w.I w.l Z S.ker
  entC : GlobalTheory.Pdv.IsEntC S.ker
  dsig : ∀ τ, (w.D Z).dsig τ = Vol.trueDsig B.R (B.hc τ)
abbrev TP : Type 1 :=
  ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (O : Obj (w.D Z)), TruePt K w Z O → Prop
def IsTrueWith (P : TP) (D : D7) (O : Obj D) : Prop :=
  ∃ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (O' : Obj (w.D Z)) (p : TruePt K w Z O'),
    P K B f T w Z O' p ∧ (⟨D, O⟩ : Σ D : D7, Obj D) = ⟨w.D Z, O'⟩
def IsTrue (D : D7) (O : Obj D) : Prop := IsTrueWith (fun _ _ _ _ _ _ _ _ => True) D O
abbrev objF {eps : ℝ} (Fm : FamP eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) : Obj (Fm.D x i) :=
  ⟨Fm.L x i, Fm.gatT x i, Fm.Gx x i, Fm.Gy x i, Fm.GK, Fm.X x i, Fm.cX, Fm.ex x hx i⟩
def TrueF {eps : ℝ} (Fm : FamP eps) : Prop := ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), IsTrue (Fm.D x i) (objF Fm x hx i)
end GlobalTheory.Core.Cls
end


