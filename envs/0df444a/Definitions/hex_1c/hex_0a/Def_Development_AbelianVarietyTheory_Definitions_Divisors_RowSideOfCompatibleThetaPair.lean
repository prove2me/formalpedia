-- Prove2me | Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:40:17.261162+00:00
-- url     : https://prove2.me/theorems/1c0a7ef4-4a4a-5321-bf90-8ea05f5e9755
-- title:
--   Row Side Of Compatible Theta Pair
-- statement:
--   Definitions and structural lemmas for Row Side Of Compatible Theta Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RowSideOfCompatibleThetaPair.lean

import Mathlib
import Definitions.hex_89.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TupleReadBaseTupleEqFamily
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_ca.hex_64.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_signs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_3b.hex_f0.Thm_Formalism_L2_NChoicePick_tied
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.BigTop
namespace GlobalTheory.Fc.Ind
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
@[reducible] def rowSideOfCompatibleThetaPair (P : RowSideFamily ex) : IndefiniteRowSideFullHecke ex where
  Gp := P.Gp
  Pl0 := P.Pl0
  I0 := P.I0
  T := P.T
  A3 := P.A3
  P0 := P.P0
  ψ0 := P.ψ0
  Ps := P.Ps
  ψs := P.ψs
  Zs := P.Zs
  S0 := P.S0
  S1 := P.S1
  Dc := P.Dc
  Sp := P.Sp
  C := P.C
  NuC := P.NuC
  I := P.I
  JA := P.JA
  JM := P.JM
  div := P.tied.div
  amb0 := P.tied.amb0
  mjH := P.tied.mjH
  cen0 := P.tied.cen0
abbrev zscOf (P : RowSideFamily ex) (Del h0 : ℕ) (c : ℝ) : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3 :=
  (rowSideOfCompatibleThetaPair P).zsc Del h0 c
variable {Rc : Formalism.L2.RecT ex} {P : RowSideFamily ex} {Dcf : ∀ Zs : DefSub P.A3.fam3.amb3, DefCols (P.A3.side3 P.Ps P.ψs Zs)}
  {Spf : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (Dcf Zs)} {S : Formalism.L2.SG.SpectralTiesReal.STiesR Rc}
def ptOf (pin : RowSideDetermined Rc.T P) {Del h0 : ℕ} (hDel : D.s.Del = (Del : ℚ)) (hh0 : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ)) {c : ℝ}
    (B : RealTB Rc P Dcf Spf (zscOf P Del h0 c) S) (Qp : RealPins B.Q) (Qr : RealRec B.Q) : PtAt ex c where
  P := rowSideOfCompatibleThetaPair P
  Del := Del
  h0 := h0
  hDel := hDel
  hh0 := hh0
  Dcf := Dcf
  Spf := Spf
  gamDvd := pin.gamDvd
  T := B.T
  alg := B.alg
  R := B.Q.Rl
  charW := B.Q.charW
  zs := B.Q.zs
  s0 := B.Q.s0
  s1 := B.Q.s1
  dc := B.Q.dc
  stdChar := B.Q.stdChar
  signs := B.Q.signs
  cG := B.Q.cG
  Sx := B.Q.Sx
  nexp := B.Q.nexp
  stdV := B.Q.stdV
  stdX := B.Q.stdX
  host := B.Q.host
  err_eq := B.Q.err_eq
  vpos := B.Q.vpos
  κ := B.κ
  v₀ := B.v₀
  fw := B.fw
  bar := B.bar
  O := B.O
  pins := B.pins
  rhoGeo := B.rhoGeo
  equivAll := B.equivAll
  cTie := B.cTie
  phase := B.phase
  qGuard := Qp.qGuard
  hF := Qp.hF
  phsOne := Qp.phsOne
  prXunit := Qp.prXunit
  grpRecPin := Qp.grpRecPin
  fdiag := Qp.fdiag
  eGtie := Qp.eGtie
  betaStd := Qp.betaStd
  tupT := Qr.tupT
  hm := Qr.hm
  Tp := Qr.Tp
  tupXi := Qr.recR.tupXi
  tupAt := Qr.recR.tupAt
  tupTie := Qr.tupTie
  tupT_tup := Qr.tupT_tup
  muEq := Qr.muEq
def Part.pt {D : D7} {O : Obj D} {c : ℝ} (b : Part D O c) : PtAt O.ex c :=
  ptOf b.pin b.DH.2.1 b.DH.2.2 b.B b.pins b.Rr
abbrev PtP : Type 1 := ∀ (D : D7) (O : Obj D) (c : ℝ), PtAt O.ex c → Prop
def onPt (G : PtP) : BdP Part := fun D O c b => G D O c b.pt
def PRows : BdP Part := fun _ _ _ b => b.pt.Rows
example {D : D7} {O : Obj D} {c : ℝ} (b : Part D O c) (C CH : ℝ) : L3 C CH D O c b ↔ (b.pt.S false).L3 (b.pt.N C CH) := Iff.rfl
example {D : D7} {O : Obj D} {c : ℝ} (b : Part D O c) : PNmj D O c b ↔ b.pt.ExportRow := Iff.rfl
end GlobalTheory.Fc.Ind
end


