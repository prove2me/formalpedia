-- Prove2me | Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
-- name    : P2M_NonzeroPlacesLifts_435d0cd3ea15
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T07:56:53.883289+00:00
-- url     : https://prove2.me/theorems/ab5f8bab-3191-53ff-9bd8-26e07266eeb4
-- title:
--   Nonzero Places Over Primes Lifts
-- statement:
--   Definitions and structural lemmas for Nonzero Places Over Primes Lifts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. Same declarations as the published module of the same title, with a few long field statements named by small helper abbreviations so that the module compiles quickly.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroPlacesOverPrimesLifts.lean

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReadPk
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_62.hex_a9.Thm_Formalism_FG_InjVAux_HasOrd_sub
import Theorems.hex_02.hex_bc.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_sub
import Theorems.hex_59.hex_dc.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_sub
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_42.hex_3b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TDim_G_eq
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_15.hex_5d.Thm_Formalism_L2_Col_CoordAt_sub
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_55.hex_8f.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_sub
import Theorems.hex_ad.hex_a8.Thm_Formalism_L2_Th1_F_EndoZ_T_sub
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_5f.hex_7a.Thm_Formalism_L2_Th1_F_LatOnly_G_eq
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_e9.hex_ce.Thm_Formalism_LT_InvIntP_Low_sub
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_64.hex_0d.Thm_GlobalTheory_DatumLaw_Pat_block
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_00.hex_49.Thm_GlobalTheory_IsHomothetic_G_eq
import Theorems.hex_a8.hex_58.Thm_GlobalTheory_JetConj_JetRel_sub
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_4b.hex_55.Thm_GlobalTheory_SymLevelInv_block
import Theorems.hex_b3.hex_0b.Thm_GlobalTheory_SymLevelMul_block
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3.Tr
namespace GlobalTheory.Mem.R3.Rw
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
variable {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z₀ : w.Lt} {hX : B.fields.Ok} {Wt : Set B.places.Pl}
  {z₀ : Dat (w.st Z₀) w.I hX T Wt} {q : RowPk w z₀} {o : q.Over}
structure Moved.Copy (m : Moved o) : Prop where
  core : HEq m.z.core (coreJ (a := ⟨Z₀.W, Z₀.V, Z₀.S, Z₀.N, Z₀.G⟩) ⟨q.W o.η o.hη, o.V, o.S, o.N, o.G⟩ z₀.core)
  R : HEq m.z.R (real3 (a := ⟨Z₀.W, Z₀.V, Z₀.S, Z₀.N, Z₀.G⟩) ⟨q.W o.η o.hη, o.V, o.S, o.N, o.G⟩ (iK := z₀.alg) z₀.R)
abbrev Moved.p2mCohRep (m : Moved o) : Prop :=
  HEq m.t.rep q.t.rep
abbrev Moved.p2mCohJE (m : Moved o) : Prop :=
  ∀ b, HEq (m.t.ch b).jE (q.t.ch b).jE
abbrev Moved.p2mCohJM (m : Moved o) : Prop :=
  ∀ b, HEq (m.t.ch b).jM (q.t.ch b).jM
abbrev Moved.p2mCohJX (m : Moved o) : Prop :=
  ∀ b, HEq (m.t.ch b).jX (q.t.ch b).jX
abbrev Moved.p2mCohEW (m : Moved o) : Prop :=
  HEq m.t.lf.eW q.t.lf.eW
abbrev Moved.p2mCohJMt (m : Moved o) : Prop :=
  HEq m.t.lf.jMt q.t.lf.jMt
structure Moved.Coh (m : Moved o) : Prop where
  tupT : HEq m.y.tupT q.y.tupT
  PY : HEq m.y.PY.ψ q.y.PY.ψ
  PW : HEq (fun i => (m.y.PW i).ψ) fun i => (q.y.PW i).ψ
  rep : Moved.p2mCohRep m
  jE : Moved.p2mCohJE m
  jM : Moved.p2mCohJM m
  jX : Moved.p2mCohJX m
  eW : Moved.p2mCohEW m
  jMt : Moved.p2mCohJMt m
abbrev ReadPk.p2mPinJE {m : Moved o} {s : Side0 o} (r : ReadPk m s) : Prop :=
  ∀ x, HEq (r.Y.Ish.jE x).1 ((m.t.ch true).jE x)
abbrev ReadPk.p2mPinJZ {m : Moved o} {s : Side0 o} (r : ReadPk m s) : Prop :=
  ∀ x, HEq (r.Y.Iz.jE x).1 ((m.t.ch false).jE x)
abbrev ReadPk.p2mPinEW {m : Moved o} {s : Side0 o} (r : ReadPk m s) : Prop :=
  ∀ i x, HEq (r.Y.mj.eW i x) (m.t.lf.eW i x)
abbrev ReadPk.p2mPinJMt {m : Moved o} {s : Side0 o} (r : ReadPk m s) : Prop :=
  ∀ μ h i x, HEq (r.Y.IL.jMt μ h i x).1 (m.t.lf.jMt μ i x)
structure ReadPk.Pin {m : Moved o} {s : Side0 o} (r : ReadPk m s) : Prop where
  rep : ∀ π, (principalLevelFrame.rowRepR m.z.R.θ (r.Y.eFT π)).Iso (m.t.rep π)
  jE : ReadPk.p2mPinJE r
  heq_eigen_embedding_zero : ReadPk.p2mPinJZ r
  eW : ReadPk.p2mPinEW r
  jMt : ReadPk.p2mPinJMt r
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure Pre2 (K : Ctx) (w : ColW B f T) : Type 1 where
  Z₀ : w.Lt
  hX : B.fields.Ok
  Wt : Set B.places.Pl
  z : Dat (w.st Z₀) w.I hX T Wt
  q : RowPk w z
  g : GIs2 K w Z₀.G
  coh : Coh B T
  grp : GrpTrue Z₀.N f
  grpAt : GrpAt (w.st Z₀) w.I
  kap : DV.KapDef (w.D Z₀)
  intersectionNumber_baseChange : Holds z.R z.F
  exAt : z.R.toRealDat.ExAt
  inGeo : GlobalTheory.RealGeo.InGeo z.geo
  core : CoreP z
  exact : Wt = z.W1 (F0K K.s (w.D Z₀))
  sub : ∀ v ∈ Wt, B.places.resChar v ∈ T.pl
  supp : ∀ v, v ∉ Wt → T.psi v = 1
  std : z.Std
def HasPk : WP := fun K _ _ _ w => Nonempty (Pre2 K w)
structure HoldsL {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) : Prop where
  heckeR : ∀ t, (A3.A.fam.R t).OkH ∧ (A3.rowI t).InertRationalAdjoint
  heckeL : ∀ j t, (A3.A.fam.L j t).OkH ∧ (A3.liftI j t).InertRationalAdjoint
  hecke : R.PHecke F
  gUnit : R.PGUnit F
  gEquiv : R.PGEquiv F
  block : (R.toCx3 F).zs.InBlock
  liftTest : Formalism.IndefR.Rat.LiftTest (R.toCx3 F)
  liftTestB : Formalism.IndefR.Rat.LiftTestB (R.toCx3 F) false
  liftOnto : ∀ hW, HeckeIntertwiningLifts A3 (R.toCx3 F) hW → U2.OntoC A3 (R.toCx3 F) F.P0 F.ψ0 F.P1 F.ψ1 hW
  unif : R.toRealDat.LUnif
  mLat : (R.toCx3 F).MLat false
  levW : R.PLevW F
  thmA : R.PThmA
  sumW : (R.toCx3 F).PartsW false
  aux : UnusedChoiceStatements R F
  ok : A3.fam3.Ok3 1
  sep : A3.fam3.TypesSep3
def LowerUnitaryCaseCondition : Prop := GroupRetwisting.Step KPx (fun _ _ _ _ => True) fun K B f T => ∀ w : ColW B f T, Pinned K B f T w →
  ∀ (Z : w.Lt) (hX : B.fields.Ok) (Wt : Set B.places.Pl) (z : Dat (w.st Z) w.I hX T Wt), GrpTrue Z.N f → GrpAt (w.st Z) w.I →
    z.R.toRealDat.ExAt → GlobalTheory.RealGeo.InGeo z.geo → HoldsL z.R z.F
def NonzeroPlacesOverPrimesLifts : Prop := StepW Pinned fun K B f T w => ∀ (Z : w.Lt) (hX : B.fields.Ok) (Wt : Set B.places.Pl)
  (z : Dat (w.st Z) w.I hX T Wt), GrpTrue Z.N f → GrpAt (w.st Z) w.I → DV.KapDef (w.D Z) →
    HoldsL z.R z.F → ∀ v ∈ z.W1 (F0K K.s (w.D Z)), B.places.resChar v ∈ T.pl
def WeightCaseCondition : Prop := StepW Start fun K B f T w => ∀ (Z : w.Lt) (hX : B.fields.Ok) (Wt : Set B.places.Pl)
  (z : Dat (w.st Z) w.I hX T Wt), GrpTrue Z.N f → GrpAt (w.st Z) w.I → DV.KapDef (w.D Z) → z.R.toRealDat.ExAt →
    GlobalTheory.RealGeo.InGeo z.geo → CoreP z → GIs2 K w Z.G → Wt = z.W1 (F0K K.s (w.D Z)) → (∀ v ∈ Wt, B.places.resChar v ∈ T.pl) →
    Holds z.R z.F
def BkLaw (D : D7) : Prop := WeightDegreeSizes.RationalMapValues D → D.BuRational
structure St {K : Ctx} (P : Pre2 K w) : Type 1 where
  o : P.q.Over
  fits : o.Fits
  G_eq : o.G = P.Z₀.G
  etaF : o.V.div.etaF = 6 * K.s.x ^ (-K.C.P.CF)
  bk : BkLaw (w.D o.Z)
  m : Moved o
  copy : m.Copy
  coh : m.Coh
  s : Side0 o
  r : ReadPk m s
  pin : r.Pin
def HasBare : WP := fun K _ _ _ w => ∃ (P : Pre2 K w) (x : St P), IsEmpty x.o.N.nd.Loc ∧ ∀ j v, x.o.η j v = 0
abbrev RowsSame.p2mRep {K : Ctx} {Z Z' : w.Lt} {p0 : BaseLevelRowSide (w.D Z)} {p0' : BaseLevelRowSide (w.D Z')} (t : RowsT K w Z Wt p0)
    (t' : RowsT K w Z' Wt p0') : Prop :=
  HEq (fun π => principalLevelFrame.rowRepR t'.r.z.R.θ (t'.r.Y.eFT π)) fun π => principalLevelFrame.rowRepR t.r.z.R.θ (t.r.Y.eFT π)
abbrev RowsSame.p2mJE {K : Ctx} {Z Z' : w.Lt} {p0 : BaseLevelRowSide (w.D Z)} {p0' : BaseLevelRowSide (w.D Z')} (t : RowsT K w Z Wt p0)
    (t' : RowsT K w Z' Wt p0') : Prop :=
  HEq (fun x => (t'.r.Y.Ish.jE x).1) fun x => (t.r.Y.Ish.jE x).1
abbrev RowsSame.p2mJZ {K : Ctx} {Z Z' : w.Lt} {p0 : BaseLevelRowSide (w.D Z)} {p0' : BaseLevelRowSide (w.D Z')} (t : RowsT K w Z Wt p0)
    (t' : RowsT K w Z' Wt p0') : Prop :=
  HEq (fun x => (t'.r.Y.Iz.jE x).1) fun x => (t.r.Y.Iz.jE x).1
structure RowsSame {K : Ctx} {Z Z' : w.Lt} {p0 : BaseLevelRowSide (w.D Z)} {p0' : BaseLevelRowSide (w.D Z')} (t : RowsT K w Z Wt p0)
    (t' : RowsT K w Z' Wt p0') : Prop where
  Xg : t'.r.z.Xg = t.r.z.Xg
  tr : t'.r.z.tr = t.r.z.tr
  core : HEq t'.r.z.core (coreJ (a := ⟨Z.W, Z.V, Z.S, Z.N, Z.G⟩) ⟨Z'.W, Z'.V, Z'.S, Z'.N, Z'.G⟩ t.r.z.core)
  R : HEq t'.r.z.R (real3 (a := ⟨Z.W, Z.V, Z.S, Z.N, Z.G⟩) ⟨Z'.W, Z'.V, Z'.S, Z'.N, Z'.G⟩ (iK := t.r.z.alg) t.r.z.R)
  cG : HEq t'.r.z.cG t.r.z.cG
  tup : HEq t'.r.Y.tup t.r.Y.tup
  tupT : HEq t'.r.Y.tupT t.r.Y.tupT
  PY : HEq t'.r.Y.PY.ψ t.r.Y.PY.ψ
  PW : HEq (fun i => (t'.r.Y.PW i).ψ) fun i => (t.r.Y.PW i).ψ
  rep : RowsSame.p2mRep t t'
  jE : RowsSame.p2mJE t t'
  heq_eigen_embedding_zero : RowsSame.p2mJZ t t'
  eE : HEq t'.r.Y.eE t.r.Y.eE
  jA : HEq t'.r.Y.jA t.r.Y.jA
  jA0 : HEq t'.r.Y.jA0 t.r.Y.jA0
  eMt : HEq t'.r.Y.eMt t.r.Y.eMt
  eW : HEq t'.r.Y.mj.eW t.r.Y.mj.eW
  jW : HEq t'.r.Z.jW t.r.Z.jW
  eRR : HEq t'.r.Z.eRR t.r.Z.eRR
  eRR0 : HEq t'.r.Z.eRR0 t.r.Z.eRR0
def p0To {Z : w.Lt} (p0 : BaseLevelRowSide (w.D Z)) (S : SStage B w.C Z.W) (G : GJStage B w.C) : BaseLevelRowSide (w.D ⟨Z.W, Z.V, S, Z.N, G⟩) :=
  ⟨{ Amb := p0.s.Amb
     instAmb := p0.s.instAmb
     instAmbi := p0.s.instAmbi
     instAmbf := p0.s.instAmbf
     Mult := p0.s.Mult
     instMult := p0.s.instMult
     instMulti := p0.s.instMulti
     instMultf := p0.s.instMultf
     multZero := (by with_unfolding_all exact (p0.s.multZero :))
     multTop := (by with_unfolding_all exact (p0.s.multTop :))
     io := (by with_unfolding_all exact (p0.s.io :))
     Mtilde := (by with_unfolding_all exact (p0.s.Mtilde :))
     cen := (by with_unfolding_all exact (p0.s.cen :))
     eOp := (by with_unfolding_all exact (p0.s.eOp :))
     eOp_idem := (by with_unfolding_all exact (p0.s.eOp_idem :))
     eOp_sa := (by with_unfolding_all exact (p0.s.eOp_sa :))
     eOp_tie := (by with_unfolding_all exact (p0.s.eOp_tie :))
     RR := p0.s.RR
     RR_frames := (by with_unfolding_all exact (p0.s.RR_frames :))
     jEE := (by with_unfolding_all exact (p0.s.jEE :))
     jEE_basis := (by with_unfolding_all exact (p0.s.jEE_basis :))
     jEE_norm := (by with_unfolding_all exact (p0.s.jEE_norm :)) }⟩
end GlobalTheory.Mem.R3.Rw
end


