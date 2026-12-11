-- Prove2me | Definitions.hex_56.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyExtAnd
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyExtAnd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T21:40:15.990476+00:00
-- url     : https://prove2.me/theorems/56ce4adc-b3f2-5d24-9587-04bfd3eb3e4e
-- title:
--   Nonempty Ext And
-- statement:
--   Definitions and structural lemmas for Nonempty Ext And, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyExtAnd.lean

import Mathlib
import Definitions.hex_ed.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RatInEig
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_0b.hex_94.Thm_GlobalTheory_TwInputs_TwJoin_Sb_eq
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwInputs
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX ReciprocityTheory.Gal
  NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Col2 GlobalTheory.HeightCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def RealSide.Framed {D : D7} (X : RealSide D) : Prop :=
  ∀ (j : Fin D.R.m) hV, GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues.FramePin X.core X.R.toRealDat j X.core.σ₀ hV
section At
variable (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (nch : NChoice D) (xd : ThData D) (first : Prop) {G : Type}
  [iG : Group G] [fG : Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {C : Formalism.L2.Pj.CoreJ D} [aC : Algebra C.Q.c.F D.what₂.LL]
  (R : RealDat3 D A3 C.Q.c.F) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd)
  (geo : GlobalTheory.RealGeo.GeoHalf C R.toRealDat fun _ => 1) (S : RatDat D.ntw) (YS : NExpRealS R cG S)
def TwAt (_H : NExpRealH R cG S YS) (cf : CharFrame D) : Type 1 :=
  TwJoin hL D nch xd first R F cG geo S YS cf
variable {hL D nch xd first R F cG geo S YS}
theorem TwAt.Sb_eq {H : NExpRealH R cG S YS} {cf : CharFrame D} (a : TwAt hL D nch xd first R F cG geo S YS H cf) :
    a.X.R.Sb = R.Sb := TwJoin.Sb_eq a
end At
def TwAt.ofBundles {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} {nch : NChoice D} {xd : ThData D} {first : Prop}
    (X : RealSide D) (Y : SerSide X (twEOf xd)) (g : GalSide D) (h1 : g.cf = X.R.C) (h2 : g.lam.C = X.R.C) (hF : FieldOk X)
    (cg : CGTrue hL D g.wd) (hb : first → ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → BaseTup Y (nch.twI w))
    (H : NExpRealH X.R X.cG Y.S Y.YS) : TwAt hL D nch xd first X.R X.F X.cG X.geo Y.S Y.YS H X.R.C :=
  TwJoin.mk X rfl HEq.rfl HEq.rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl Y rfl HEq.rfl g h1 h2 rfl hF cg hb
def TwExt (hL : GlobalTheory.Published.LocalLanglandsGL) : NExt hL := fun _ B _ T w Z _ _ t nch _ xd c =>
  TwAt hL (w.st Z).toD7 nch xd (T = TwDat.untw B T.pl) t.r.z.R t.r.z.F t.r.z.cG t.r.z.geo _ c.row.nexp c.row.hecke (TC.cf w.I w.l Z)
def extAnd {hL : GlobalTheory.Published.LocalLanglandsGL} (E E' : NExt hL) : NExt hL := fun K B f T w Z Wt p0 t nch n xd c =>
  E K B f T w Z Wt p0 t nch n xd c × E' K B f T w Z Wt p0 t nch n xd c
section Rows
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt}
  {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)} {t : RowsT K w Z Wt p0} {nch : NChoice (w.D Z)} {n : NchT w Z Wt nch}
  {xd : ThData (w.D Z)}
def extAndNone (E : NExt hL) (c : NCore hL t n) :
    extAnd E (NExt.none hL) K B f T w Z Wt p0 t nch n xd c ≃ E K B f T w Z Wt p0 t nch n xd c := Equiv.prodPUnit _
def NXAnd.fst {E E' : NExt hL} (y : NX hL (extAnd E E') K B f T w Z Wt p0 t nch n xd) : NX hL E K B f T w Z Wt p0 t nch n xd :=
  ⟨y.1, y.2.1⟩
def NXAnd.snd {E E' : NExt hL} (y : NX hL (extAnd E E') K B f T w Z Wt p0 t nch n xd) : NX hL E' K B f T w Z Wt p0 t nch n xd :=
  ⟨y.1, y.2.2⟩
example {c : NCore hL t n} (a : TwExt hL K B f T w Z Wt p0 t nch n xd c) : a.X.R.Sb = t.r.z.R.Sb := TwAt.Sb_eq a
example {c : NCore hL t n} (a : TwExt hL K B f T w Z Wt p0 t nch n xd c) : a.X.R.C = TC.cf w.I w.l Z := a.C_eq
end Rows
end GlobalTheory.TwInputs
end


