-- Prove2me | Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
-- name    : Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:10:54.928016+00:00
-- url     : https://prove2.me/theorems/df260f89-6640-5930-a096-52db26da99c0
-- title:
--   Weak Characterisation With Error
-- statement:
--   Definitions and structural lemmas for Weak Characterisation With Error, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeakCharacterisationWithError.lean

import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
section Err
open Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace RealDat3
def withErr (R : RealDat3 D A3 Ks) (e : type_of% R.err0) : RealDat3 D A3 Ks :=
  { R with toRealDat := { R.toRealDat with err0 := e } }
variable {R : RealDat3 D A3 Ks} {F : Face3 D A3}
def _root_.Formalism.IndefR.Links.reErr {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Am : DefAmb Bs}
    (X : CxData Am) (e : type_of% X.err0) : CxData Am := { X with err0 := e }
end RealDat3
end Err
section Three
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face3 D A3}
namespace RealDat3
variable (R : RealDat3 D A3 Ks)
def updS (kap : ℝ) (lam : type_of% R.lam3) : RealDat3 D A3 Ks :=
  { R with toRealDat := R.toRealDat.upd6 kap R.lam, lam3 := lam }
def Eig0 (i : Fin D.R.m) (t : T) (p : A3.fam3.base3.Ix) (l : ℝ) : Prop :=
  R.Wp3 i p ≠ ⊥ ∧ ∀ x ∈ R.Wp3 i p, R.thG i t (LinearMap.adjoint (R.thG i t) x) = (l : ℂ) • x
variable (F) in

def EigOff (i : Fin D.R.m) (p : A3.fam3.base3.Ix) (v : InfinitePlace D.what₂.LL) (l : ℝ) : Prop :=
  PartX F.cr (R.toCx3 F) false i p v ∧ SimX F.cr (R.toCx3 F) false i p v l
variable {R}
end RealDat3
variable (D A3 Ks) in

def ThreeFaceBaseDatumExists (F : Face3 D A3) : Prop := ∃ R : RealDat3 D A3 Ks, R.toRealDat.Pre0 F.lv2 ∧ R.IsInert ∧ R.IsTup ∧ R.AllPlaces
def FormsExist (F : Face3 D A3) (Geo : RealDat D A3.A Ks → Prop) : Prop :=
  ∀ R : RealDat3 D A3 Ks, R.toRealDat.Pre1 F.lv2 → R.toRealDat.IsChainW → R.toRealDat.IsThPW → R.toRealDat.FullY → R.toRealDat.FullP →
    ∃ nW FW err0, (R.toRealDat.upd5 nW FW R.mu R.twPl err0).grp_chiW ∧ Geo (R.toRealDat.upd5 nW FW R.mu R.twPl err0)
end Three
end Formalism.IndefR.Links
end


