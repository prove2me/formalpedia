-- Prove2me | Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
-- name    : Formalism_LocalToGlobal_Divisibility_RecBridge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:57:15.498355+00:00
-- url     : https://prove2.me/theorems/7a1c9373-93b0-47c0-8fae-79fab64b99cd
-- title:
--   Rec Bridge
-- statement:
--   Definitions and structural lemmas for Rec Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean

import Mathlib
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_e8.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ShiftIdealSgFl
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
import Definitions.hex_15.hex_65.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieOp
import Definitions.hex_15.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieMu
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_6a.hex_a5.Thm_P2M_Formalism_L2_Indef_Examples__four_wf0_f09ec81eba5b
import Theorems.hex_e0.hex_aa.Thm_P2M_Formalism_L2_Indef_Examples__four_wf1_910da18cdf10
import Theorems.hex_12.hex_4b.Thm_P2M_Formalism_L2_Indef_Examples__three_wf0_e39c78b3882a
import Theorems.hex_8d.hex_9e.Thm_P2M_Formalism_L2_Indef_Examples__three_wf1_0926f3d3ec2d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
section PartA
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end PartA
section Pos
variable {K : Type} [Field K] [NumberField K]
end Pos
section Kap
variable {K : Type} [Field K] [NumberField K]
end Kap
section Word
open Formalism.BasicNotions
def WordFacts {D : D7} (L : SizeData₂ D) (C Cabs : ℝ) (u : D.what₂.Word) : Prop :=
  (D.div.Nu u).L.map ((D.div.Bk u).restrictScalars (𝓞 D.what₂.LL)) ≤ D.div.cc ∧
  (D.div.Bk u ≠ 0 → Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X D.div.RR.dualB D.div.RR.dualX (D.div.Bk u) ≤
    D.div.h u) ∧
  D.div.RR.muDual + D.div.h u - L.Fo ≤ L.MAIN u +
    C * (D.host.TT.card : ℝ) * L.sc.a * L.La + C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs * L.sc.eps)
end Word
section Clauses
open Formalism.BasicNotions
variable {D : D7} {Bs : DefBase D.what₂.LL} {Df0 Df1 : DefSide Bs} {Dc : DefCols Df1} {Sp : SPer Dc} {Nn : IndefNum Bs}
def htLink (P : IndefCoreR Df0 Df1 Dc Sp Nn) (w : Dc.Mem) : ℝ :=
  Formalism.HN.htMap (Pi.basisFun D.what₂.LL (Fin (Dc.a w))) (Dc.Xc w) (Pi.basisFun D.what₂.LL (Fin P.cols.D)).dualBasis
    (Formalism.HN.dualFrame P.cols.XE) (P.cols.col.B w)
end Clauses
section PartB
open Formalism.BasicNotions
structure NumRecTie (Nd : NumDatum) {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) (Tl : ℕ) (Nc : ℝ) : Prop where
  mainT : Nd.mainT Tl = L.MAIN u
  card : (Nd.TT.card : ℝ) = (D.host.TT.card : ℝ)
  a : Nd.sc.a = L.sc.a
  La : Nd.La = L.La
  B0 : Nd.B0 = L.B0
  Nc : Nc = L.Nc
  m : (Nd.R.m : ℝ) = (D.R.m : ℝ)
  x : Nd.sc.x = L.sc.x
  eps : Nd.sc.eps = L.sc.eps
end PartB
section PartC
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
variable {D : D7}
def Compl3 (L : SizeData₂ D) (Z : DivX D) (Csz C : ℝ) : Prop :=
  ∀ u u', |(hExpl6 D L Z Csz u + (∑ t : D.host.TT, (L.aT t : ℝ)) * Real.log ((D.mem u).A.T : ℝ)) -
    (hExpl6 D L Z Csz u' + (∑ t : D.host.TT, (L.aT t : ℝ)) * Real.log ((D.mem u').A.T : ℝ))| ≤
    C * ((D.host.TT.card : ℝ) * L.sc.a * L.La + (D.R.m : ℝ) * L.B0)
end PartC
section PartD
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
structure DivisionRows {D : D7} (L : SizeData₂ D) : Type 1 where

  G : Type
  [grp : Group G]
  [fin : Fintype G]

  Pl0 : Type

  T : Type

  A : FamIn D.what₂.LL G Pl0 T D.R.m

  s : ℕ
  hOk : A.fam.Ok s
  hsep : A.fam.TypesSep

  P0 : Subgroup G
  ψ0 : P0 →* D.what₂.LLˣ

  P1 : Subgroup G
  ψ1 : P1 →* D.what₂.LLˣ

  Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)
  Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)
  Zsc : DefSub A.fam.amb → IndefScale A.fam.base

  Zs : DefSub A.fam.amb
  stable : Zs.Stable
  inBlock : Zs.InBlock

  what₂ : IndefRows (A.side P0 ψ0 Zs)
attribute [instance] DivisionRows.grp DivisionRows.fin
def sgRec {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) (w : HeightOneSpectrum (𝓞 D.what₂.LL)) : ℝ :=
  ((⌊ur D (D.plEq.symm w) (L.sg u (D.plEq.symm w))⌋ : ℤ) : ℝ)
structure DivisionPackage {D : D7} {L : SizeData₂ D} (Rw : DivisionRows L) (C Cabs : ℝ) : Type 1 where

  Cp : ℝ
  CHp : ℝ

  cf : ConvFace Rw.A.fam.base

  Pk : IndefPkgR Rw.A.fam.amb (faceOf Rw.A Rw.P0 Rw.ψ0 Rw.P1 Rw.ψ1 Rw.Dc Rw.Sp Rw.Zsc) cf Cp CHp

  hZs : Pk.Zs = Rw.Zs

  hRows : HEq Pk.core.base.toIndefRows Rw.what₂

  X0 : BaseLevelRowSide D

  I : DivisionCompatibilityData D Rw.A Rw.P0 Rw.ψ0 Rw.P1 Rw.ψ1 Pk.Zs Pk.core.base.toIndefData Pk.core.cols.toIndefData X0 (Rw.Dc Pk.Zs)

  NuC : ∀ w, Submodule (𝓞 D.what₂.LL) (Fin ((Rw.Dc Pk.Zs).a w) → D.what₂.LL)

  tied : DivisionCompatible D Rw.A Rw.P0 Rw.ψ0 Rw.P1 Rw.ψ1 Pk.Zs Pk.core.base.toIndefData Pk.core.cols.toIndefData X0 Pk.core.cols.col NuC I

  Pl : Type
  [plF : Fintype Pl]
  [plD : DecidableEq Pl]

  R : D.what₂.Word → RecNums Rw.A.fam.base.J Pl

  Nu : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin ((Rw.Dc Pk.Zs).a (I.wU u)) → D.what₂.LL)

  inp : ∀ u, DivInputs0R Pk.core (R u) (I.wU u) (Nu u) (sgRec L u)

  dcPt : ∀ (u : D.what₂.Word) (t : Rw.T) (x : Fin ((Rw.Dc Pk.Zs).a (I.wU u)) → D.what₂.LL)
    (F : Fin ((Rw.A.side Rw.P1 Rw.ψ1 Pk.Zs).nV t) → D.what₂.LL),
    D.what₂.embLL ((Rw.Dc Pk.Zs).Pt (I.wU u) t x F) =
      D.what₂.perCol u (I.tup t) (D.jN u (I.eNu u x)) (I.jA t ((rV0 D Rw.A Rw.P1 Rw.ψ1 t).mulVec F))

  shift : ∀ u, NuC (I.wU u) = shiftLat (Nu u) (sgRec L u)

  hTie : ∀ u, (R u).hu - meanLog Pk.core.cols.κ = D.div.h u

  foTie : 2 * FoOfR Pk.core = L.Fo

  rhs : ∀ u, (R u).rhs ≤ L.MAIN u + C * (D.host.TT.card : ℝ) * L.sc.a * L.La +
    C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs * L.sc.eps)
attribute [instance] DivisionPackage.plF DivisionPackage.plD
def DivisionPackage.colBr {D : D7} {L : SizeData₂ D} {Rw : DivisionRows L} {C Cabs : ℝ} (P : DivisionPackage Rw C Cabs) : Formalism.L2.G.ServJoint.ColBr D where
  Gp := Rw.G
  Pl0 := Rw.Pl0
  T := Rw.T
  m := D.R.m
  A := Rw.A
  P0 := Rw.P0
  ψ0 := Rw.ψ0
  Ps := Rw.P1
  ψs := Rw.ψ1
  Zs := P.Pk.Zs
  S0 := P.Pk.core.base.toIndefData
  S1 := P.Pk.core.cols.toIndefData
  X0 := P.X0
  Dc := Rw.Dc P.Pk.Zs
  I := P.I
structure BridgeRows {eps : ℝ} (Fm : FamP eps) (Rw : Σ' x0 : ℝ, ∀ x, Fm.x1 < x → x0 ≤ x → ∀ i : Fm.Ix x, DivisionRows (Fm.L x i))
    (Cabs CH : ℝ) : Prop where
  pkg : DIVinN Fm → ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (h : Rw.1 ≤ x) (i : Fm.Ix x), Nonempty (DivisionPackage (Rw.2 x hx h i) C Cabs)
  adm2 : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Formalism.MainNotions.LocalQuadraticParts.adm2 (Fm.D x i) (Fm.L x i)
  cut : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∀ μ, Formalism.BasicNotions.DV.Used (Fm.D x i) μ → Formalism.L2.G.ServJoint.CutUp (Fm.D x i) μ
  c3 : ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Compl3 (Fm.L x i) (Fm.X x i) Fm.Csz C
  hh : DIVinN Fm → Formalism.MainNotions.LocalQuadraticParts.FrameNumberBoundFamily Fm Fm.Csz CH
  c2 : Formalism.MainNotions.LocalQuadraticParts.ComplementTwoFamily Fm
  c5 : Formalism.MainNotions.LocalQuadraticParts.ComplementCountFamily Fm
  bu : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.D x i).BuRational
  rr : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.D x i).RRFull
  la : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, 0 ≤ (Fm.L x i).La
end PartD
section PartE
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
structure DivisionRowsFace {D : D7} (L : SizeData₂ D) : Type 1 where
  Bs : DefBase D.what₂.LL
  Am : DefAmb Bs
  fc : DefSub Am → DefFace Bs
  Zs : DefSub Am
  stable : Zs.Stable
  inBlock : Zs.InBlock
  wf0 : (fc Zs).Df0.WF
  wf1 : (fc Zs).Df1.WF
  what₂ : IndefRows (fc Zs).Df0
structure DivisionPackageFace {D : D7} {L : SizeData₂ D} (Rw : DivisionRowsFace L) (C Cabs : ℝ) : Type 1 where
  Cp : ℝ
  CHp : ℝ
  cf : ConvFace Rw.Bs
  Pk : IndefPkgR Rw.Am Rw.fc cf Cp CHp
  hZs : Pk.Zs = Rw.Zs
  hRows : HEq Pk.core.base.toIndefRows Rw.what₂
  wU : D.what₂.Word → (Rw.fc Pk.Zs).Dc.Mem
  eNu : ∀ u, (Fin ((Rw.fc Pk.Zs).Dc.a (wU u)) → D.what₂.LL) ≃ₗ[D.what₂.LL] (D.div.Nu u).V
  eRR : (Fin Pk.core.cols.D → D.what₂.LL) ≃ₗ[D.what₂.LL] D.div.RR.V
  NuC : ∀ w, Submodule (𝓞 D.what₂.LL) (Fin ((Rw.fc Pk.Zs).Dc.a w) → D.what₂.LL)
  hNu : ∀ u, HLatTie (D.div.Nu u) (NuC (wU u)) ((Rw.fc Pk.Zs).Dc.Xc (wU u)) (eNu u)
  hRR : HLatTie D.div.RR Pk.core.cols.RR Pk.core.cols.XE eRR
  hBk : ∀ u x y, D.div.Bk u (eNu u x) (eRR y) = Pk.core.cols.col.B (wU u) x y
  tup : Rw.Bs.Tup → D.what₂.Tup
  eV : ∀ t, (Fin ((Rw.fc Pk.Zs).Df1.nV t) → D.what₂.LL) → D.what₂.Amb (tup t)
  brTied : (Formalism.L2.G.ServJointF.ColBrF.mk Rw.Bs (Rw.fc Pk.Zs).Df1 (Rw.fc Pk.Zs).Dc wU (fun u x => eNu u x) tup eV
    Pk.core.cols.μ).Tied
  Pl : Type
  [plF : Fintype Pl]
  [plD : DecidableEq Pl]
  R : D.what₂.Word → RecNums Rw.Bs.J Pl
  Nu : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin ((Rw.fc Pk.Zs).Dc.a (wU u)) → D.what₂.LL)
  inp : ∀ u, DivInputs0R Pk.core (R u) (wU u) (Nu u) (sgRec L u)
  shift : ∀ u, NuC (wU u) = shiftLat (Nu u) (sgRec L u)
  hTie : ∀ u, (R u).hu - meanLog Pk.core.cols.κ = D.div.h u
  foTie : 2 * FoOfR Pk.core = L.Fo
  rhs : ∀ u, (R u).rhs ≤ L.MAIN u + C * (D.host.TT.card : ℝ) * L.sc.a * L.La +
    C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs * L.sc.eps)
attribute [instance] DivisionPackageFace.plF DivisionPackageFace.plD
structure BridgeRowsF {eps : ℝ} (Fm : FamP eps) (Rw : Σ' x0 : ℝ, ∀ x, Fm.x1 < x → x0 ≤ x → ∀ i : Fm.Ix x, DivisionRowsFace (Fm.L x i))
    (Cabs CH : ℝ) : Prop where
  pkg : DIVinN Fm → ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (h : Rw.1 ≤ x) (i : Fm.Ix x), Nonempty (DivisionPackageFace (Rw.2 x hx h i) C Cabs)
  adm2 : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Formalism.MainNotions.LocalQuadraticParts.adm2 (Fm.D x i) (Fm.L x i)
  cut : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∀ μ, Formalism.BasicNotions.DV.Used (Fm.D x i) μ → Formalism.L2.G.ServJoint.CutUp (Fm.D x i) μ
  c3 : ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Compl3 (Fm.L x i) (Fm.X x i) Fm.Csz C
  hh : DIVinN Fm → Formalism.MainNotions.LocalQuadraticParts.FrameNumberBoundFamily Fm Fm.Csz CH
  c2 : Formalism.MainNotions.LocalQuadraticParts.ComplementTwoFamily Fm
  c5 : Formalism.MainNotions.LocalQuadraticParts.ComplementCountFamily Fm
  bu : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.D x i).BuRational
  rr : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.D x i).RRFull
  la : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, 0 ≤ (Fm.L x i).La
end PartE
end Formalism.L2.DIV
end


