-- Prove2me | Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
-- name    : Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:39:35.967188+00:00
-- url     : https://prove2.me/theorems/5243a6ea-4ab6-5e65-b8f1-d8c808443b2b
-- title:
--   Base Lifts Package Of Primitive Links
-- statement:
--   Definitions and structural lemmas for Base Lifts Package Of Primitive Links, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BaseLiftsPackageOfPrimitiveLinks.lean

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_bb.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_EvTieP
import Definitions.hex_70.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsSumOfMemISup
import Definitions.hex_f9.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_UnitaryTwoPackage
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_d9.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfUnitHypotheses
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Three2
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
structure HkDat3 (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) where

  Hk : Type

  ev : A3.fam3.base3.Ix → Hk → D.what₂.LL

  ev_inj : Function.Injective ev
namespace RealDat3
variable (R : RealDat3 D A3 Ks) (F : Face3 D A3)
def convOf (H : HkDat3 A3) : ConvFace A3.fam3.base3 where
  primes := R.toRealDat.fam_Sb ∧ R.toRealDat.fam_pl_onto ∧ R.in_onto
  symLevel := R.toRealDat.grp_levels F.lv2
  sg0 := A3.A.v0.embedding
  Hk := H.Hk
  ev := H.ev
  ev_inj := H.ev_inj
def PHecke : Prop := (∃ hE, HeckeIntertwiningDefinite A3 (R.toCx3 F) hE) ∧ ∃ hW, HeckeIntertwiningLifts A3 (R.toCx3 F) hW
def PGUnit : Prop :=
  (∀ (g : G) (x y : (R.toCx3 F).EE), ⟪R.gEx F g x, R.gEx F g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    ∀ j (g : G) (x y : (R.toCx3 F).W j), ⟪R.gWx F j g x, R.gWx F j g y⟫_ℂ = ⟪x, y⟫_ℂ
def PGEquiv : Prop := GEquiv3 A3 (R.toCx3 F) (R.gEx F) ∧ LiftGroupEquivariance A3 (R.toCx3 F) (R.gWx F)
def PLevE : Prop :=
  LevType3 A3 (R.toCx3 F) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) (R.gEx F) false F.P0 F.ψ0 ∧
    LevType3 A3 (R.toCx3 F) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) (R.gEx F) true F.P1 F.ψ1
def PrincipalLevelBijective : Prop := PrincipalLevelBijectivity A3 (R.toCx3 F) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc)
def PLevW : Prop :=
  LevelTypeOfLifts A3 (R.toCx3 F) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) (R.gWx F) false F.P0 F.ψ0
def PEig0 : Prop := ∃ C0, LiftsEig3 A3 (R.toCx3 F) F.P0 F.ψ0 C0 ∧ LiftsTyp3 A3 C0
def PPos : Prop := 0 < R.kap ∧ ∀ i t p v, 0 < R.lam3 i t p v
def PThmA : Prop :=
  ∀ i t, Lift.IsLamP (R.thG i t) (LinearMap.adjoint (R.thG i t)) (R.Wp3 i) fun p => R.lam3 i t p A3.A.v0
def PThmB : Prop := Lift.IsKap D.R.m (fun t => R.Th t ∘ₗ LinearMap.adjoint (R.Th t)) R.EEp3 R.lamN R.kap
variable {R F}
end RealDat3
structure PrimRows3 (R : RealDat3 D A3 Ks) (F : Face3 D A3) : Prop where
  heckeR : ∀ t, (A3.A.fam.R t).OkH ∧ (A3.rowI t).InertRationalAdjoint
  heckeL : ∀ j t, (A3.A.fam.L j t).OkH ∧ (A3.liftI j t).InertRationalAdjoint
  hecke : R.PHecke F
  gUnit : R.PGUnit F
  gEquiv : R.PGEquiv F
  block : (R.toCx3 F).zs.InBlock
  rowTest : Formalism.IndefR.Rat.RowTest (R.toCx3 F)
  liftTest : Formalism.IndefR.Rat.LiftTest (R.toCx3 F)
  liftTestB : Formalism.IndefR.Rat.LiftTestB (R.toCx3 F) false
  liftOnto : ∀ hW, HeckeIntertwiningLifts A3 (R.toCx3 F) hW → U2.OntoC A3 (R.toCx3 F) F.P0 F.ψ0 F.P1 F.ψ1 hW
  pos : ∀ b, (lv (F.fc (R.toCx3 F).zs) b).Pos
  posScal : R.PPos
  levE : R.PLevE F
  h2P : R.PrincipalLevelBijective F
  thmB : R.PThmB
  sumE : ∀ b, (R.toCx3 F).PartsE b
  unif : R.toRealDat.LUnif
  mLat : (R.toCx3 F).MLat false
  levW : R.PLevW F
  thmA : R.PThmA
  sumW : (R.toCx3 F).PartsW false
  scalConj : (R.toCx3 F).GalD F.cr false
  dimParts : (R.toCx3 F).DimParts false
structure UnusedChoiceStatements (R : RealDat3 D A3 Ks) (F : Face3 D A3) : Prop where
  ex : R.toRealDat.ExAt
  conj : R.toRealDat.PConj
  levelW : R.toRealDat.LLevelW F.lv2
  integral : R.toRealDat.LIntegral
structure CovolumeOntoIsometryConditions (R : RealDat3 D A3 Ks) (F : Face3 D A3)
    (sEE : (R.toCx3 F).EE →ₗ⋆[ℂ] (F.fc (R.toCx3 F).zs).Sp.HH) (H : HkDat3 A3) (C CH : ℝ) : Prop extends PrimRows3 R F where
  w1 : ∀ w, (R.toCx3 F).W1 F.cr (R.num F C CH) w → w ∈ R.twPl
  covol : ((R.toCx3 F).data F.cr false).L3 (R.num F C CH)
  onto : ((R.toCx3 F).data F.cr false).ON (R.num F C CH)
  lamLow : ((R.toCx3 F).data F.cr true).L6 (R.num F C CH)
  seeIso : (R.toCx3 F).SEEIso sEE
  miStar : (R.toCx3 F).MIstar2 (F.eV (R.toCx3 F).zs) sEE
  fun0 : ((R.toCx3 F).data F.cr false).FUN (R.num F C CH)
end Three2
section Geo3
open Formalism.L2.Geo Formalism.MainNotions Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Gm : DV.Geo D.what₂.LL} {Lv : Type} {Fam : ShimFam D Gm Lv} (Kp : FormsKPkg Fam) [Algebra Kp.fs.KO D.what₂.LL]
structure GeometricWeakCharacterisation (R : RealDat3 D A3 Kp.fs.KO) (F : Face3 D A3) (e : G ≃* Kp.Hb) : Prop where
  char : R.WeakCharacterisation F
  geo : GeoTied Kp R.toRealDat e
  conj : R.toRealDat.PConj
end Geo3
end Formalism.IndefR.Links
end


