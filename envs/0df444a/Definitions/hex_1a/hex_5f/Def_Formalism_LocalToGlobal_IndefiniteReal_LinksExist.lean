-- Prove2me | Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LinksExist
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:21:10.466257+00:00
-- url     : https://prove2.me/theorems/1a5f77db-f3b2-5176-97b1-edf1dfe2196a
-- title:
--   Links Exist
-- statement:
--   Definitions and structural lemmas for Links Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExist.lean

import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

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
section Stages2L
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace RealDat
variable {R : RealDat D A Ks} {F : Face D A}
end RealDat
end Stages2L
section Stages3
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
end Stages3
section Stages4
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
namespace RealDat
variable (R : RealDat D A Ks) (F)
def Eig0 (i : Fin D.R.m) (t : T) (p : A.fam.base.Ix) (l : ℝ) : Prop :=
  R.Wp i p ≠ ⊥ ∧ ∀ x ∈ R.Wp i p, R.thG i t (LinearMap.adjoint (R.thG i t) x) = (l : ℂ) • x
def EigOff (i : Fin D.R.m) (p : A.fam.base.Ix) (v : InfinitePlace D.what₂.LL) (l : ℝ) : Prop :=
  ∃ b, PartX F.cr (R.toCx F) b i p v ∧ (b = false ∨ ¬ PartX F.cr (R.toCx F) false i p v) ∧ SimX F.cr (R.toCx F) b i p v l
variable {R F}
end RealDat
variable (D A Ks) in

def SeedExists (F : Face D A) : Prop := ∃ R : RealDat D A Ks, R.Pre0 F
variable (D A Ks) in

def ModelsExist (F : Face D A) : Prop := ∀ R : RealDat D A Ks, R.Pre0 F → ∃ R' : RealDat D A Ks, R'.Pre1 F
variable (D A Ks) in

def ArithExists (F : Face D A) : Prop :=
  ∀ R : RealDat D A Ks, R.Pre1 F → R.IsChain → R.FullY → R.IsThP → R.FullP →
    ∃ nW FW mu twPl err0, (R.upd5 nW FW mu twPl err0).grp_chiW ∧ (R.upd5 nW FW mu twPl err0).IsTup F
end Stages4
end Formalism.IndefR.Links
end


