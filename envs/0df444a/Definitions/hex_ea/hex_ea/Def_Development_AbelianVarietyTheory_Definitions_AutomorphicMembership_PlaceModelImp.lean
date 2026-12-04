-- Prove2me | Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T06:45:50.312487+00:00
-- url     : https://prove2.me/theorems/eaeadbed-5527-58f1-9df2-af502278edfc
-- title:
--   Place Model Imp
-- statement:
--   Definitions and structural lemmas for Place Model Imp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PlaceModelImp.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
namespace GlobalTheory.Mem
abbrev Late (B : Base) (C : Cols B) : Type _ := Col2.TC.Later B C
abbrev Late.st {B : Base} {C : Cols B} (a : Late B C) : Stages := ⟨B, C, a.W, a.V, a.S, a.N, a.G⟩
abbrev Late.D {B : Base} {C : Cols B} (a : Late B C) : D7 := a.st.toD7
abbrev Stages.toLate (X : Stages) : Late X.B X.C := ⟨X.W, X.V, X.S, X.N, X.G⟩
namespace R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C)
def ds {V : HSp a.D} {S : a.D.what₂.Tau → SPar} (M : DSModel V S) : @DSModel b.D ((V)) ((S)) where
  H := (M.H)
  nacg := (M.nacg)
  ips := (M.ips)
  σ := (M.σ)
  lam := (M.lam)
  ε := (M.ε)
  fr := (M.fr)
  enum := (M.enum)
  ds := (M.ds)
  fr_unit := (M.fr_unit)
  fr_gram := (M.fr_gram)
def coefA {V : HSp a.D} (c : CoefA V) : @CoefA b.D ((V)) where
  W := (c.W)
  nW := (c.nW)
  iW := (c.iW)
  fW := (c.fW)
  ρ := (c.ρ)
def chFr (c : CharFrame a.D) : CharFrame b.D where
  P := (c.P)
  W := (c.W)
  mu0 := (c.mu0)
  eta := (c.eta)
  chiPsi := (c.chiPsi)
  del := (c.del)
  del' := (c.del')
  isMu0 := (c.isMu0)
  isEta := (c.isEta)
  isChi := (c.isChi)
  isDel := (c.isDel)
  isDel' := (c.isDel')
def levCh {T : Type} (L : Links.LevCh a.D T) : Links.LevCh b.D T where
  C := chFr b L.C
  xiH := (L.xiH)
  mu0 := (L.mu0)
  eta := (L.eta)
  xi := (L.xi)
  Pg := (L.Pg)
  Q := (L.Q)
  chi := (L.chi)
  xiR := (L.xiR)
  ΛY := (L.ΛY)
  ΛX := (L.ΛX)
  ΛV := (L.ΛV)
  ΛW := (L.ΛW)
  βY := (L.βY)
  βX := (L.βX)
  βV := (L.βV)
  βW := (L.βW)
def par (Q : Par a.D) : Par b.D where
  H := (Q.H)
  l := (Q.l)
  c := (Q.c)
  Dw := (Q.Dw)
  Xo := (Q.Xo)
  eO := (Q.eO)
def core (T : Core a.D) : Core b.D where
  Q := par b T.Q
  U := (T.U)
  V := (T.V)
  dict := (T.dict)
  mu := (T.mu)
  Kf := (T.Kf)
  pb := (T.pb)
def coreJ (T : CoreJ a.D) : CoreJ b.D where
  toCore := core b T.toCore
  cE := (T.cE)
  chiW := (T.chiW)
  x₀ := (T.x₀)
  iota := (T.iota)
def wt {j : ℕ} (w : WeightFamilies.Wt a.D j) : WeightFamilies.Wt b.D j where
  aP := (w.aP)
  aM := (w.aM)
  aPlus_antitone := (w.aPlus_antitone)
  aM_anti := (w.aM_anti)
  n := (w.n)
  n_even := (w.n_even)
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
def fam {m : ℕ} (A : FamIn a.D.what₂.LL G Pl0 T m) : FamIn b.D.what₂.LL G Pl0 T m := (A)
def fam3 {Ty : Type} {m : ℕ} (A : FamIn3 a.D.what₂.LL G Pl0 I0 Ty T m) : FamIn3 b.D.what₂.LL G Pl0 I0 Ty T m := (A)
@[reducible] def alg {Ks : Type} [Field Ks] (i : Algebra Ks a.D.what₂.LL) : Algebra Ks b.D.what₂.LL := (i)
def famReal {m : ℕ} {A : FamIn a.D.what₂.LL G Pl0 T m} {cR cL lR lL} (x : Bridge.FamReal a.D A cR cL lR lL) :
    Bridge.FamReal b.D (fam b A) ((cR)) ((cL)) ((lR)) ((lL)) where
  R := (x.R)
  L := (x.L)
  rankR := (x.rankR)
  rankL := (x.rankL)
def famM (A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m) : FamIn b.D.what₂.LL G Pl0 T b.D.R.m := (A)
def famInThreeCoefficientChange (A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m) : FamIn3 b.D.what₂.LL G Pl0 I0 (List ℕ) T b.D.R.m := (A)
def face {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m} (x : Face a.D A) : Face b.D (famM b A) where
  P0 := (x.P0)
  ψ0 := (x.ψ0)
  P1 := (x.P1)
  ψ1 := (x.ψ1)
  Dc := (x.Dc)
  Sp := (x.Sp)
  Zsc := (x.Zsc)
def face3 {A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m} (x : Face3 a.D A) : Face3 b.D (famInThreeCoefficientChange b A) where
  P0 := (x.P0)
  ψ0 := (x.ψ0)
  P1 := (x.P1)
  ψ1 := (x.ψ1)
  Dc := (x.Dc)
  Sp := (x.Sp)
  Zsc := (x.Zsc)
section Leaves
set_option linter.unusedVariables false
theorem autFun_imp : ∀ V f, @IsAutFun a.D V f → @IsAutFun b.D ((V)) ((f)) := fun V f h =>
  { left := (h.left)
    level := (h.level)
    cont := (h.cont) }
variable (a) in

def autFunB : type_of% (@IsAutFun b.D) := @fun V f => @IsAutFun a.D ((V)) ((f))
theorem autFunSm_imp : ∀ θ V f, @IsAutFunSm a.D θ V f → @IsAutFunSm b.D ((θ)) ((V)) ((f)) := fun θ V f h =>
  { toIsAutFun := (autFun_imp b V f h.toIsAutFun)
    smooth := (h.smooth)
    zfin := (h.zfin)
    growth := (h.growth) }
variable (a) in

def autFunSmB : type_of% (@IsAutFunSm b.D) := @fun θ V f => @IsAutFunSm a.D ((θ)) ((V)) ((f))
theorem multMap_imp : ∀ V S θ M J χ f, @IsMultMap a.D V S θ M J χ f → @IsMultMap b.D ((V)) ((S)) ((θ)) ((ds b M)) ((J)) ((χ)) ((f)) := fun V S θ M J χ f h =>
  { aut := fun v => (autFunSm_imp b θ V (f v) (h.aut v))
    cusp := (h.cusp)
    lev := (h.lev)
    equiv := (h.equiv)
    cont := (h.cont) }
variable (a) in

def multMapB : type_of% (@IsMultMap b.D) := @fun V S θ M J χ f => @IsMultMap a.D ((V)) ((S)) ((θ)) ((ds a M)) ((J)) ((χ)) ((f))
variable (a) in

theorem multMap_eq : @IsMultMap b.D = @multMapB B C a b := by
  funext V S θ M J χ f
  exact propext ⟨fun h => (multMap_imp a V S θ M J χ f h), fun h => (@multMap_imp B C a b V S θ (@ds B C b a V S M) J χ f h)⟩
variable (a) in

def thetaFunB : type_of% (@IsThetaFunO b.D) := @fun ψ S T f => @IsThetaFunO a.D ((ψ)) ((S)) ((T)) ((f))
variable (a) in

def vacuumB : type_of% (@IsVacuum b.D) := @fun m n x1 x2 x3 x4 x5 x6 x7 => @IsVacuum a.D m n ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7))
variable (a) in

def placeModelB : type_of% (@IsPlaceModel b.D) := @fun m n x1 x2 x3 x4 x5 x6 x7 x8 => @IsPlaceModel a.D m n ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8))
variable (a) in

def itWB : type_of% (@IsItW b.D) := @fun V W S S' θ M M' ω pt It => @IsItW a.D ((V)) ((W)) ((S)) ((S')) ((θ)) ((ds a M)) ((ds a M')) ((ω)) ((pt)) ((It))
variable (a) in

def pairSetupB : type_of% (@Fock.Sk.PairSetup b.D) := @fun ψ θ S T x1 x2 x3 x4 x5 x6 => @Fock.Sk.PairSetup a.D ((ψ)) ((θ)) ((S)) ((T)) ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6))
variable (a) in

def inertTieB : type_of% (@Bridge.InertTie b.D) := @fun G i1 i2 P I Ty T m A x1 x2 x3 => @Bridge.InertTie a.D G i1 i2 P I Ty T m ((A)) ((x1)) ((x2)) ((x3))
variable (a) in

def famTieB : type_of% (@Bridge.FamTie b.D) := @fun G i1 i2 P T m A cR cL lR lL x x1 x2 x3 x4 x5 x6 x7 x8 x9 => @Bridge.FamTie a.D G i1 i2 P T m ((A)) ((cR)) ((cL)) ((lR)) ((lL)) ((famReal a x)) ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))
variable (a) in

def weilDatumB : type_of% (@IsWeilDatumO b.D) := @fun ψ S T x1 x2 ω => @IsWeilDatumO a.D ((ψ)) ((S)) ((T)) ((x1)) ((x2)) ((ω))
variable (a) in

def weilFullB : type_of% (@WeilFull.IsWeilFull b.D) := @fun ψ S T x1 x2 ω => @WeilFull.IsWeilFull a.D ((ψ)) ((S)) ((T)) ((x1)) ((x2)) ((ω))
variable (a) in

def multB : type_of% (@Mult.Mult b.D) := @fun V S θ M J χ => (@Mult (@Late.D B C a) V S θ (@ds B C b a V S M) J χ)
variable (a) in

theorem mult_eq : @Mult.Mult b.D = @multB B C a b := by
  funext V S θ M J χ
  delta Mult.Mult
  rewrite [multMap_eq a b]
  exact (Eq.refl (multB a b θ M J χ))
end Leaves
variable (a) in

def multTB : type_of% (@MultT b.D) := @fun V S θ M J χ => (@MultT (@Late.D B C a) V S θ (@ds B C b a V S M) J χ)
variable (a) in

theorem multT_eq : @MultT b.D = @multTB B C a b := by
  funext V S θ M J χ
  delta MultT
  rewrite [mult_eq a b]
  exact (Eq.refl (multTB a b θ M J χ))
def castAlong {α β : Type} (e : α = β) (x : α) : {y : β // HEq x y} :=
  Classical.choice ⟨⟨cast e x, (cast_heq e x).symm⟩⟩
section LiftTypes
variable {D : D7} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def IoYT (m : type_of% (@MultT D)) (R : RealDat D A Ks) : Type :=
  ∀ t k, m R.θ (R.MY (k + 1)) (levS _ (R.βY (k + 1)) (R.toLevCh.datYt t (k + 1) R.toLevCh.triv))
      (levChi _ (R.βY (k + 1)) (R.toLevCh.datYt t (k + 1) R.toLevCh.triv)) →ₗ[ℂ]
    m R.θ (R.MY k) (levS _ (R.βY k) (R.toLevCh.datYt t k R.toLevCh.triv)) (levChi _ (R.βY k) (R.toLevCh.datYt t k R.toLevCh.triv))
def IoXT (m : type_of% (@MultT D)) (R : RealDat D A Ks) : Type :=
  ∀ t, LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e) →ₗ[ℂ]
    m R.θ (R.MY (D.R.m - 1)) (levS _ (R.βY (D.R.m - 1)) (R.toLevCh.datYt t (D.R.m - 1) R.toLevCh.triv))
      (levChi _ (R.βY (D.R.m - 1)) (R.toLevCh.datYt t (D.R.m - 1) R.toLevCh.triv))
end LiftTypes
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
def ioYB {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m} (R : RealDat a.D A Ks) : IoYT (@multTB B C b a) R :=
  (castAlong (congrArg (fun m : type_of% (@MultT a.D) => IoYT (@m) R) (multT_eq b a)) ((R.ioY))).1
def ioXB {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m} (R : RealDat a.D A Ks) : IoXT (@multTB B C b a) R :=
  (castAlong (congrArg (fun m : type_of% (@MultT a.D) => IoXT (@m) R) (multT_eq b a)) ((R.ioX))).1
end R3.Tr
end GlobalTheory.Mem
end


