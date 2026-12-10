-- Prove2me | Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T09:48:17.661501+00:00
-- url     : https://prove2.me/theorems/f08fced5-05dc-53f1-b7dc-d6f97295b0d6
-- title:
--   Nonzero Places Over Primes
-- statement:
--   Definitions and structural lemmas for Nonzero Places Over Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroPlacesOverPrimes.lean

import Mathlib
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Top.Bl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical in

def FK (s : Scale) (D : D7) (j p : ℕ) : ℝ :=
  if ∃ i, p = D.host.g i then FTypeG D j
  else if D.host.cls p = PrimeClass.ramD then FRamD D j
  else if (G.IsResidueClassZero D p ∨ G.IsSg D p) ∧ (p : ℝ) ≤ s.X'' D.R.n then FInert D j p
  else 0
def F0K (s : Scale) (D : D7) (y : HeightOneSpectrum (𝓞 D.what₂.LL)) (j : Fin D.R.m) : ℝ :=
  FK s D (j.1 + 1) (D.what₂.places.resChar (D.plEq.symm y))
section Reading
open Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type}
  [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3} {X0 : BaseLevelRowSide D}
  {Y : R3.Read (A3 := A3) R.toRealDat F.lv2 X0}
def MjAre (Z : R3.ReadL R F X0 Y) (Xd : DivX D) : Prop :=
  ∃ J : MjHIds D A3.A Xd (A3.indefDown (R3.s0Of R F)), MjHTie D A3.A Xd (A3.indefDown (R3.s0Of R F)) Z.jW J
def AmbAre (_Z : R3.ReadL R F X0 Y) (a : AmbForm D (RowSide.sharp D)) (a0 : AmbForm D X0.s) : Prop :=
  (∃ J, AmbTie D A3.A (RowSide.sharp D) a F.P1 F.ψ1 Y.tup Y.jA J) ∧ ∃ J, AmbTie D A3.A X0.s a0 F.P0 F.ψ0 Y.tup Y.jA0 J
end Reading
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
structure RowsT (K : Ctx) (w : ColW B f T) (Z : w.Lt) (Wt : Set B.places.Pl) (p0 : BaseLevelRowSide (w.D Z)) : Type 1 where
  hX : B.fields.Ok
  r : R3.RowsAre (w.st Z) w.I hX T Wt (Equiv.refl _) p0
  exAt : r.z.R.toRealDat.ExAt
  inGeo : GlobalTheory.RealGeo.InGeo r.z.geo
  grpAt : R3.GrpAt (w.st Z) w.I
  grp : GrpTrue Z.N f
  mu : V4.MuIsW (w.st Z) f T Wt w.I.xi
  exact : Wt = r.z.W1 (F0K K.s (w.D Z))
  untw : ∀ v, v ∉ Wt → ∀ j, 1 ≤ j → j ≤ B.R.m → (w.D Z).what₂.Ij (w.D Z).what₂.mu0 j v = 0 ∧ (w.D Z).what₂.jw (w.D Z).what₂.mu0 j v = 0
  emt0 : ∀ u F G, inner ℂ ((w.D Z).eMt u F) ((w.D Z).eMt u G) = TC.ipMt w.I w.l u w.I.mu0 F G
  emt : ∀ u (a : (w.D Z).what₂.Tup), a ≠ (w.D Z).what₂.mu0 → ∀ F G,
    inner ℂ ((w.D Z).eMtTw u a F) ((w.D Z).eMtTw u a G) = TC.ipMt w.I w.l u a F G
  etaF : Z.V.div.etaF = 6 * K.s.x ^ (-K.C.P.CF)
  rowInt : GlobalTheory.PerQ.RowInt w.I w.l Z
  idx : ∀ Y : DivX (w.st Z).toD7, MjAre r.Z Y → IdxDefs (w.D Z) Y
structure ObjT {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} (O : Obj2 (w.D Z)) (t : RowsT K w Z Wt O.p0) : Prop where
  amb : AmbAre t.r.Z O.amb O.amb0
  mjH : MjAre t.r.Z O.X
  kapR : ∀ σ, O.X.kapR σ = kapSharp (w.D Z)
def DatGood : WP := fun K B f T w =>
  ∃ (Z : w.Lt) (hX : B.fields.Ok) (z : R3.Dat (w.st Z) w.I hX T {v | B.places.resChar v ∈ T.pl}),
    GIs2 K w Z.G ∧ GrpTrue Z.N f ∧ R3.GrpAt (w.st Z) w.I ∧ DV.KapDef (w.D Z) ∧ z.R.toRealDat.ExAt ∧ GlobalTheory.RealGeo.InGeo z.geo ∧
    (Formalism.L2.Pj.LawsCore z.core.toCore ∧ z.core.Q.Canon ∧ (∀ j, 1 ≤ (z.core.Q.Dw j).p + (z.core.Q.Dw j).q) ∧ z.core.pb = f.P.pb) ∧
    z.Std ∧ (∀ v ∈ z.W1 (F0K K.s (w.D Z)), B.places.resChar v ∈ T.pl) ∧ ∀ v, v ∉ z.W1 (F0K K.s (w.D Z)) → T.psi v = 1
def Supp : WP := fun K B f T w => T = TwDat.untw B T.pl ∨ DatGood K B f T w
structure Coh (B : Base) (T : TwDat B) : Prop where
  same : ∀ v v', (∀ x ∈ B.LL0, 0 ≤ B.places.val v x ↔ 0 ≤ B.places.val v' x) → T.Q v = T.Q v' ∧ T.k v = T.k v' ∧ T.psi v = T.psi v'
  roots : ∀ v, ∃ z : B.LL, IsPrimitiveRoot z (B.places.resChar v ^ T.k v)
def Start : WP := fun K B f T w => Pinned K B f T w ∧ Supp K B f T w ∧ Coh B T
def DatEx : Prop := StepW Pinned fun _ B f T w => ∀ (Z : w.Lt) (hX : B.fields.Ok), GrpTrue Z.N f → R3.GrpAt (w.st Z) w.I →
  ∃ z : R3.Dat (w.st Z) w.I hX T {v | B.places.resChar v ∈ T.pl}, z.R.toRealDat.ExAt ∧ GlobalTheory.RealGeo.InGeo z.geo
def UnitaryCaseCondition : Prop := StepW Pinned fun _ B f T w => ∀ (Z : w.Lt) (hX : B.fields.Ok) (Wt : Set B.places.Pl)
  (z : R3.Dat (w.st Z) w.I hX T Wt), GrpTrue Z.N f → R3.GrpAt (w.st Z) w.I → z.R.toRealDat.ExAt →
    GlobalTheory.RealGeo.InGeo z.geo → R3.Holds z.R z.F
def NonzeroPlacesOverPrimes : Prop := StepW Pinned fun K B f T w => ∀ (Z : w.Lt) (hX : B.fields.Ok) (Wt : Set B.places.Pl)
  (z : R3.Dat (w.st Z) w.I hX T Wt), GrpTrue Z.N f → R3.GrpAt (w.st Z) w.I → DV.KapDef (w.D Z) →
    R3.Holds z.R z.F → ∀ v ∈ z.W1 (F0K K.s (w.D Z)), B.places.resChar v ∈ T.pl
def Below (D D' : D7) (v : D.what₂.places.Pl) (v' : D'.what₂.places.Pl) : Prop :=
  ∀ (x : 𝓞 D.what₂.LL) (x' : 𝓞 D'.what₂.LL), D.what₂.embLL (x : D.what₂.LL) = D'.what₂.embLL (x' : D'.what₂.LL) →
    (x ∈ (D.plEq v).asIdeal ↔ x' ∈ (D'.plEq v').asIdeal)
def NonzeroPlacesInvariant : Prop := StepW Pinned fun K B f T w => ∀ (B' : Base) (f' : Fr B'.toPre) (T' : TwDat B') (w' : ColW B' f' T'), Enl B B' →
  HEq f' f → Pinned K B' f' T' w' → HEq w'.px w.px → HEq w'.I.sel w.I.sel → HEq w'.I.J w.I.J → HEq w'.δ w.δ →
  ∀ (Z : w.Lt) (Z' : w'.Lt) (hX : B.fields.Ok) (hX' : B'.fields.Ok) (Wt : Set B.places.Pl) (Wt' : Set B'.places.Pl)
    (z : R3.Dat (w.st Z) w.I hX T Wt) (z' : R3.Dat (w'.st Z') w'.I hX' T' Wt'),
    GrpTrue Z.N f → R3.GrpAt (w.st Z) w.I → DV.KapDef (w.D Z) → GrpTrue Z'.N f' → R3.GrpAt (w'.st Z') w'.I → DV.KapDef (w'.D Z') →
    R3.Holds z.R z.F → R3.Holds z'.R z'.F →
    ∀ v v', Below (w.D Z) (w'.D Z') v v' → (v ∈ z.W1 (F0K K.s (w.D Z)) ↔ v' ∈ z'.W1 (F0K K.s (w'.D Z')))
abbrev NCondition : Type 2 := ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (Wt : Set B.places.Pl)
  (p0 : BaseLevelRowSide (w.D Z)) (_ : RowsT K w Z Wt p0) (nch : NChoice (w.D Z)) (_ : NchT w Z Wt nch) (_ : ThData (w.D Z)), Type 1
abbrev SPosition : Type 2 := ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (Wt : Set B.places.Pl)
  (p0 : BaseLevelRowSide (w.D Z)) (_ : RowsT K w Z Wt p0) (_ : ColT w Z), Type 1
abbrev OComponent₂ : Type 2 := ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (Wt : Set B.places.Pl)
  (O : Obj2 (w.D Z)) (_ : RowsT K w Z Wt O.p0), Type 1
abbrev RPosition : Type 2 := ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (Wt : Set B.places.Pl)
  (p0 : BaseLevelRowSide (w.D Z)) (_ : RowsT K w Z Wt p0), Type 1
structure Slots : Type 2 where
  Rx : RPosition
  Nx : NCondition
  Sx : SPosition
  Ox : OComponent₂
structure Lv2 (𝒮 : Slots) (K : Ctx) (w : ColW B f T) (Z : w.Lt) : Type 1 where
  g : GIs2 K w Z.G
  coh : Coh B T
  Wt : Set B.places.Pl
  p0 : BaseLevelRowSide (w.D Z)
  what₂ : RowsT K w Z Wt p0
  rx : 𝒮.Rx K B f T w Z Wt p0 what₂
structure Lv3 (𝒮 : Slots) (K : Ctx) (w : ColW B f T) (Z : w.Lt) : Type 1 extends Lv2 𝒮 K w Z where
  nch : NChoice (w.D Z)
  n : NchT w Z Wt nch
  xd : ThData (w.D Z)
  chiT : ∀ (k : Fin 2) (v : Z.N.nd.PlG k), ∃ x : (ZMod (B.host.g k))ˣ, orderOf x = B.host.g k - 1 ∧
    ∀ j : Fin B.R.m, Z.N.nd.chiT k v j = x ^ (2 * (j.1 + 1))
  nx : 𝒮.Nx K B f T w Z Wt p0 what₂ nch n xd
structure Lv4 (𝒮 : Slots) (K : Ctx) (w : ColW B f T) (Z : w.Lt) : Type 1 extends Lv3 𝒮 K w Z where
  col : ColumnDataSplitPrimes K w Z
  real : Formalism.L2.Theta.RealTied (w.D Z)
  dsig_eq : ∀ τ, Z.S.dsig τ = Vol.trueDsig B.R (B.hc τ)
  del : Z.S.s.Del = (Delv K.s K.cD : ℚ)
  sx : 𝒮.Sx K B f T w Z Wt p0 what₂ col.toColT
structure Built (𝒮 : Slots) (K : Ctx) (w : ColW B f T) (Z : w.Lt) (c : V4.Core K (w.st Z) f T) : Type 1 where
  pin : ColPin w
  coh : Coh B T
  g : GIs2 K w Z.G
  col : ColumnDataSplitPrimes K w Z
  what₂ : RowsT K w Z c.Wt c.O.p0
  rx : 𝒮.Rx K B f T w Z c.Wt c.O.p0 what₂
  xi : c.xi = w.I.xi
  lev : c.O.lev = col.full.1.base.lev0
  errX : c.O.errX = Formalism.L2.Herm.toErrXS col.full.1
  n : NchT w Z c.Wt c.O.nch
  nx : 𝒮.Nx K B f T w Z c.Wt c.O.p0 what₂ c.O.nch n c.O.xd
  sx : 𝒮.Sx K B f T w Z c.Wt c.O.p0 what₂ col.toColT
  ker0 : KerFam (w.D Z) col.Gt col.cmp (w.tw Z) c.O.Gy
  ker_eq : (⟨c.O.gatT, c.O.cmp, c.O.tw, c.O.ker⟩ : Σ (Gt : GatTies (w.D Z)) (cmp : LatCmp (w.D Z)) (tw : TwForms (w.D Z)),
    KerFam (w.D Z) Gt cmp tw c.O.Gy) = ⟨col.Gt, col.cmp, w.tw Z, ker0⟩
  ker : KerT col.toColT c.O.X c.O.Gy ker0
  div : DivT n c.O.X
  th : ThT n c.O.th
  obj : ObjT c.O what₂
  ox : 𝒮.Ox K B f T w Z c.Wt c.O what₂
def BuiltC (𝒮 : Slots) : CP := fun K _ _ _ w Z c => Nonempty (Built 𝒮 K w Z c)
def IsBuilt (𝒮 : Slots) : V4.Slot := positionOf (BuiltC 𝒮)
def Has2 (𝒮 : Slots) : WP := HasZ fun K _ _ _ w Z => Nonempty (Lv2 𝒮 K w Z)
def Has3 (𝒮 : Slots) : WP := HasZ fun K _ _ _ w Z => Nonempty (Lv3 𝒮 K w Z)
def Has4 (𝒮 : Slots) : WP := HasZ fun K _ _ _ w Z => Nonempty (Lv4 𝒮 K w Z)
def pinAnd (p : WP) : WP := fun K B f T w => Pinned K B f T w ∧ p K B f T w
def AmbEx (𝒮 : Slots) : Prop := StepW Pinned fun K _ _ _ w => ∀ (Z : w.Lt) (l : Lv4 𝒮 K w Z), ∃ a a0, AmbAre l.what₂.r.Z a a0
def DivEx (𝒮 : Slots) : Prop := StepW Pinned fun K B f T w => ∀ (Z : w.Lt) (l : Lv4 𝒮 K w Z), ∃ Y : DivX (w.D Z),
  Nonempty (DivT l.n Y) ∧ MjAre l.what₂.r.Z Y ∧ (∀ σ, Y.kapR σ = kapSharp (w.D Z)) ∧
    ∀ (O : Obj2 (w.D Z)) (t : RowsT K w Z l.Wt O.p0), O.X = Y → O.p0 = l.p0 → HEq t l.what₂ → Nonempty (𝒮.Ox K B f T w Z l.Wt O t)
def ThEx (𝒮 : Slots) : Prop := StepW Pinned fun K _ _ _ w => ∀ (Z : w.Lt) (l : Lv4 𝒮 K w Z), ∃ th : ThetaX (w.D Z), Nonempty (ThT l.n th)
end GlobalTheory.Mem.Top.Bl
end


