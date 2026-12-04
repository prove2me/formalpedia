-- Prove2me | Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
-- name    : Formalism_LocalToGlobal_Divisibility_RecBridgeTied
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:59:32.092159+00:00
-- url     : https://prove2.me/theorems/d13a71b1-7dc0-5c65-a7f6-54990bebb3a6
-- title:
--   Rec Bridge Tied
-- statement:
--   Definitions and structural lemmas for Rec Bridge Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_c6.hex_0a.Thm_Formalism_L2_DIV_DefFam3_side_well_formed
import Theorems.hex_aa.hex_f6.Thm_Formalism_L2_DIV_DivisionPackage_val2
import Theorems.hex_1f.hex_10.Thm_Formalism_L2_DIV_FamIn3_side_well_formed
import Theorems.hex_a5.hex_af.Thm_Formalism_L2_G_ServJointF_val2AllAtRF
import Theorems.hex_16.hex_b8.Thm_Formalism_L2_G_ServJoint_nu_into
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_ec.hex_35.Thm_Formalism_MainNotions_S_ArithAx_toF
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_6a.hex_a5.Thm_P2M_Formalism_L2_Indef_Examples__four_wf0_f09ec81eba5b
import Theorems.hex_e0.hex_aa.Thm_P2M_Formalism_L2_Indef_Examples__four_wf1_910da18cdf10
import Theorems.hex_12.hex_4b.Thm_P2M_Formalism_L2_Indef_Examples__three_wf0_e39c78b3882a
import Theorems.hex_8d.hex_9e.Thm_P2M_Formalism_L2_Indef_Examples__three_wf1_0926f3d3ec2d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
section FieldsLL
abbrev fieldsLL (D : Formalism.BasicNotions.D7) (X : Formalism.L2.Col.Fields) (e : X.Tau → (X.E →+* D.what₂.LL)) : Formalism.L2.Col.Fields :=
  { X with K := D.what₂.LL, fieldK := inferInstance, nfK := inferInstance, starK := inferInstance, emb := e }
end FieldsLL
section ColRec
open Formalism.BasicNotions Formalism.L2.Col
structure ColRec3 (X : Fields) {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
    (A3 : FamIn3 X.K G Pl0 I0 Ty T m) (P1 : Subgroup G) (ψ1 : P1 →* X.Kˣ) where
  Pr : Primes X
  Rk : Ranks
  W : Wts X Pr.Word Rk
  Ch : Chars X Pr Rk.m
  sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)
  Sg : Set ℕ
  hX : X.Ok
  Lv : LevFam X.E X.K Rk.r Pr.vGs
  Xg : Finset (Formalism.L2.Col.G0 X.E Pr.vGs Rk.r → X.K)
  m2 : ℕ
  Gc : ChGlob X Rk.m
  mu : A3.fam3.base3.Tup → Tup X.F X.E X.K Sg
  cst : ∀ t, LocCst X (rowSG Pr sel (mu t))
  Li : ∀ t, ChIdx X Pr Rk (QE sel (mu t : Chr X.F X.E X.K))
  hL : ∀ t, (Li t).Ok Ch sel (mu t) (cst t) Gc m2
  hP : ∀ t, (mtildeGSD W Ch sel (mu t) Lv).Ok
  Mem : Type
  wd : Mem → Pr.Word
  b : ∀ t, Mem → (Li t).β (m2 + 1)
  hY : ∀ t x, YbHyp (R := Rk) sel (mu t) (cst t) (Li t) (wd x) m2 (b t x)
  Am : Formalism.L2.Ker.Amb X
  hK : ∀ t x, Formalism.L2.Ker.KerEquivC W Ch sel (mu t) (cst t) (Li t) Am (wd x) m2 (b t x) (hY t x) Lv
  hF : ∀ t x j, (chF W sel (mu t) (Li t) (wd x) j).Ok
  hE : ∀ x, (evGSD W Ch sel (mu A3.fam3.base3.μ0) Lv (wd x)).Ok
  ev : ∀ (Zs : DefSub A3.fam3.amb3) t, (Fin ((A3.side3 P1 ψ1 Zs).nV t) → X.K) →ₗ[X.K] V0X W Ch sel (mu t) Xg Lv
variable {X : Fields} {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 X.K G Pl0 I0 Ty T m} {P1 : Subgroup G} {ψ1 : P1 →* X.Kˣ}
abbrev ColRec3.ker (c : ColRec3 X A3 P1 ψ1) :
    ∀ t x, ChKer c.W c.Ch c.sel (c.mu t) (c.cst t) (c.Li t) c.Lv (c.wd x) c.m2 (c.b t x) (c.hY t x) :=
  kerRec c.mu c.cst c.Li c.wd c.b c.hY c.Am c.hK
abbrev ColRec3.face (c : ColRec3 X A3 P1 ψ1) (Zs : DefSub A3.fam3.amb3) : DefCols (A3.side3 P1 ψ1 Zs) :=
  colFace c.hX (A3.side3 P1 ψ1 Zs) c.Xg c.mu c.cst c.Li c.hL c.hP c.Mem c.wd c.b c.hY c.ker c.hF (c.ev Zs)
abbrev ColRec3.memQ (c : ColRec3 X A3 P1 ψ1) (x : c.Mem) : KerChain X.K :=
  Formalism.L2.DIV.memQ (A := c.ker) (hF := c.hF) c.hE (x := x)
end ColRec
section Rows
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
variable {D : D7}
def DivisionRowsFace.ofCol3 (L : SizeData₂ D) (X : Formalism.L2.Col.Fields) (e : X.Tau → (X.E →+* D.what₂.LL)) {G : Type} [Group G] [Fintype G]
    {Pl0 I0 Ty T : Type} (A3 : FamIn3 D.what₂.LL G Pl0 I0 Ty T D.R.m) (P0 : Subgroup G) (ψ0 : P0 →* D.what₂.LLˣ)
    (P1 : Subgroup G) (ψ1 : P1 →* D.what₂.LLˣ) (c : ColRec3 (fieldsLL D X e) A3 P1 ψ1)
    (Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (c.face Zs)) (Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3)
    (Zs : DefSub A3.fam3.amb3) (stable : Zs.Stable) (inBlock : Zs.InBlock) {s : ℕ} (hOk : A3.fam3.Ok3 s)
    (hsep : A3.fam3.TypesSep3) (what₂ : IndefRows (A3.side3 P0 ψ0 Zs)) : DivisionRowsFace L where
  Bs := A3.fam3.base3
  Am := A3.fam3.amb3
  fc := Formalism.IndefR.Cx.faceOf3 A3 P0 ψ0 P1 ψ1 c.face Sp Zsc
  Zs := Zs
  stable := stable
  inBlock := inBlock
  wf0 := A3.side_well_formed hOk P0 ψ0 Zs stable inBlock hsep
  wf1 := A3.side_well_formed hOk P1 ψ1 Zs stable inBlock hsep
  what₂ := what₂
structure DivisionRowsColumns (L : SizeData₂ D) where
  X : Formalism.L2.Col.Fields
  e : X.Tau → (X.E →+* D.what₂.LL)
  G : Type
  [grp : Group G]
  [fin : Fintype G]
  Pl0 : Type
  I0 : Type
  Ty : Type
  T : Type
  A3 : FamIn3 D.what₂.LL G Pl0 I0 Ty T D.R.m
  P0 : Subgroup G
  ψ0 : P0 →* D.what₂.LLˣ
  P1 : Subgroup G
  ψ1 : P1 →* D.what₂.LLˣ
  c : ColRec3 (fieldsLL D X e) A3 P1 ψ1
  Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (c.face Zs)
  Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3
  Zs : DefSub A3.fam3.amb3
  stable : Zs.Stable
  inBlock : Zs.InBlock
  s : ℕ
  hOk : A3.fam3.Ok3 s
  hsep : A3.fam3.TypesSep3
  what₂ : IndefRows (A3.side3 P0 ψ0 Zs)
attribute [instance] DivisionRowsColumns.grp DivisionRowsColumns.fin
abbrev DivisionRowsColumns.toF {L : SizeData₂ D} (R : DivisionRowsColumns L) : DivisionRowsFace L :=
  DivisionRowsFace.ofCol3 L R.X R.e R.A3 R.P0 R.ψ0 R.P1 R.ψ1 R.c R.Sp R.Zsc R.Zs R.stable R.inBlock R.hOk R.hsep R.what₂
structure DivisionPackageColumns {L : SizeData₂ D} (Rt : DivisionRowsColumns L) (C Cabs : ℝ) extends DivisionPackageFace Rt.toF C Cabs where
  hQ : ∀ u, ChainTie (inp u).ch (Rt.c.memQ (wU u))
  h0 : ∀ u, FirstCols Rt.c.hE (hQ u)
def DivisionPackageColumns.inputs {L : SizeData₂ D} {Rt : DivisionRowsColumns L} {C Cabs : ℝ} (P : DivisionPackageColumns Rt C Cabs)
    (h2 : Formalism.MainNotions.LocalQuadraticParts.adm2 D L) (hcut : ∀ μ, Formalism.BasicNotions.DV.Used D μ → Formalism.L2.G.ServJoint.CutUp D μ)
    (hN : Formalism.BasicNotions.DV.NprimeDef D L) (u : D.what₂.Word) : DivInputsR P.Pk.core (P.R u) (P.wU u) (P.Nu u) (sgRec L u) :=
  { toDivInputs0R := P.inp u,
    val2 := Formalism.L2.G.ServJointF.val2AllAtRF D L _ P.brTied hcut h2 u (P.Nu u)
      (Formalism.L2.G.ServJoint.nu_into L hN u (P.eNu u) (P.NuC (P.wU u)) (P.Nu u) (P.hNu u).lat (P.shift u)) }
structure BridgeRowsT {eps : ℝ} (Fm : FamP eps) (Rt : Σ' x0 : ℝ, ∀ x, Fm.x1 < x → x0 ≤ x → ∀ i : Fm.Ix x, DivisionRowsColumns (Fm.L x i))
    (Cabs CH : ℝ) : Prop where
  pkg : DIVinN Fm → ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (h : Rt.1 ≤ x) (i : Fm.Ix x), Nonempty (DivisionPackageColumns (Rt.2 x hx h i) C Cabs)
  adm2 : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Formalism.MainNotions.LocalQuadraticParts.adm2 (Fm.D x i) (Fm.L x i)
  cut : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∀ μ, Formalism.BasicNotions.DV.Used (Fm.D x i) μ → Formalism.L2.G.ServJoint.CutUp (Fm.D x i) μ
  c3 : ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Compl3 (Fm.L x i) (Fm.X x i) Fm.Csz C
  hh : DIVinN Fm → Formalism.MainNotions.LocalQuadraticParts.FrameNumberBoundFamily Fm Fm.Csz CH
  c2 : Formalism.MainNotions.LocalQuadraticParts.ComplementTwoFamily Fm
  c5 : Formalism.MainNotions.LocalQuadraticParts.ComplementCountFamily Fm
  bu : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.D x i).BuRational
  rr : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.D x i).RRFull
  la : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, 0 ≤ (Fm.L x i).La
abbrev rowsTtoF {eps : ℝ} {Fm : FamP eps} (Rt : Σ' x0 : ℝ, ∀ x, Fm.x1 < x → x0 ≤ x → ∀ i : Fm.Ix x, DivisionRowsColumns (Fm.L x i)) :
    Σ' x0 : ℝ, ∀ x, Fm.x1 < x → x0 ≤ x → ∀ i : Fm.Ix x, DivisionRowsFace (Fm.L x i) :=
  ⟨Rt.1, fun x hx h i => (Rt.2 x hx h i).toF⟩
theorem BridgeRowsT.toF {eps : ℝ} {Fm : FamP eps} {Rt : Σ' x0 : ℝ, ∀ x, Fm.x1 < x → x0 ≤ x → ∀ i : Fm.Ix x, DivisionRowsColumns (Fm.L x i)}
    {Cabs CH : ℝ} (B : BridgeRowsT Fm Rt Cabs CH) : BridgeRowsF Fm (rowsTtoF Rt) Cabs CH where
  pkg := fun hN => by
    obtain ⟨C, x0, h⟩ := B.pkg hN
    exact ⟨C, x0, fun x hx0 hx h' i => (h x hx0 hx h' i).map DivisionPackageColumns.toDivisionPackageFace⟩
  adm2 := B.adm2
  cut := B.cut
  c3 := B.c3
  hh := B.hh
  c2 := B.c2
  c5 := B.c5
  bu := B.bu
  rr := B.rr
  la := B.la
end Rows
section IndefiniteRowSideFullHecke
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
def ColTie3 (P : RowSideFamily ex) (X : Formalism.L2.Col.Fields) (e : X.Tau → (X.E →+* D.what₂.LL)) (c : ColRec3 (fieldsLL D X e) P.A3 P.Ps P.ψs)
    (Sp : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (c.face Zs)) : Prop :=
  c.face P.Zs = P.Dc ∧ HEq (Sp P.Zs) P.Sp
def DivisionRowsColumns.split_model_to_place_model (P : RowSideFamily ex) (hr : RowsHold0_3 P) (X : Formalism.L2.Col.Fields) (e : X.Tau → (X.E →+* D.what₂.LL))
    (c : ColRec3 (fieldsLL D X e) P.A3 P.Ps P.ψs) (Sp : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (c.face Zs))
    (Zsc : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3) : DivisionRowsColumns L where
  X := X
  e := e
  G := P.Gp
  Pl0 := P.Pl0
  I0 := P.I0
  Ty := List ℕ
  T := P.T
  A3 := P.A3
  P0 := P.P0
  ψ0 := P.ψ0
  P1 := P.Ps
  ψ1 := P.ψs
  c := c
  Sp := Sp
  Zsc := Zsc
  Zs := P.Zs
  stable := hr.zsSt
  inBlock := hr.zsBl
  s := Classical.choose hr.famOk
  hOk := Classical.choose_spec hr.famOk
  hsep := hr.famSep
  what₂ := Classical.choose hr.rows0
def EvTie3 (P : RowSideFamily ex) (hr : RowsHold0_3 P) (X : Formalism.L2.Col.Fields) (e : X.Tau → (X.E →+* D.what₂.LL))
    (c : ColRec3 (fieldsLL D X e) P.A3 P.Ps P.ψs) (Sp : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (c.face Zs))
    (Zsc : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3) {C Cabs : ℝ}
    (Pt : DivisionPackageColumns (DivisionRowsColumns.split_model_to_place_model (L := L) P hr X e c Sp Zsc) C Cabs) : Prop :=
  (∀ t, Pt.tup t = P.I.tup t) ∧
    ∀ t (F : Fin ((P.A3.side3 P.Ps P.ψs Pt.Pk.Zs).nV t) → D.what₂.LL),
      HEq (Pt.eV t F) (P.I.jA t ((rV0 D P.A3.A P.Ps P.ψs t).mulVec F))
end IndefiniteRowSideFullHecke
end Formalism.L2.DIV
end


