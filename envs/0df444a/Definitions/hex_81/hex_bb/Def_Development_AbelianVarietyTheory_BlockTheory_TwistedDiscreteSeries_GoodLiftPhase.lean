-- Prove2me | Definitions.hex_81.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GoodLiftPhase
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GoodLiftPhase
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:33:12.600369+00:00
-- url     : https://prove2.me/theorems/81bb082e-4514-5b33-98bf-9de45c6b5bca
-- title:
--   Good Lift Phase
-- statement:
--   Definitions and structural lemmas for Good Lift Phase, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/GoodLiftPhase.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR.Links Formalism.IndefR.Cx
namespace GlobalTheory.IndefiniteRowSideFullHecke.GoodLiftPhase
section Interface
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs}
def RatTest (X : CxData A) : Prop :=
  ∀ (j : Bs.J) (t : Bs.Tup), ∃ (n : ℕ) (l : Fin n → (X.W j →ₗ[ℂ] ℂ)),
    (∀ w : X.W j, (∀ k, l k w = 0) → w = 0) ∧
      ∀ (x : A.FL j t) (k : Fin n), ∃ a : K, l k (X.θ' j t (X.jL j t x)) = Bs.v0.embedding a
def KerRat (X : CxData A) : Prop :=
  ∀ (j : Bs.J) (t : Bs.Tup),
    LinearMap.ker (X.θ' j t) = Submodule.span ℂ {u | ∃ x : A.FL j t, X.jL j t x = u ∧ X.θ' j t u = 0}
def LevelRat (X : CxData A) (b : Bool) (V : ∀ j t, Submodule K (A.FL j t)) : Prop :=
  ∀ (j : Bs.J) (t : Bs.Tup), ∀ x ∈ V j t,
    ∃ y : Fin (X.dW b j) → K, X.θ' j t (X.jL j t x) = X.w0C b j (cpt Bs.v0.embedding y)
def withLift (X : CxData A) (θ : ∀ j t, X.FLC j t →ₗ[ℂ] X.W j) : CxData A := { X with θ' := θ }
end Interface
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def liftLvl (F : Face D A) (b : Bool) : Lvl D.what₂.LL G := A.fam.lvlA (F.lvl b).P (F.lvl b).ψ
def goodLift (F : Face D A) (b : Bool) (j : Fin D.R.m) (t : T) : Submodule D.what₂.LL (A.fam.amb.FL j t) :=
  LinearMap.range ((A.fam.L j t).S.gaOp (A.fam.L j t).r (goodAt (liftLvl F b).X (liftLvl F b).P (liftLvl F b).ψ))
def cxPhase (R : RealDat D A Ks) (F : Face D A) (ph : Fin D.R.m → ℂ) : CxData A.fam.amb :=
  withLift (R.toCx F) fun j t =>
    Tw.map (E := (R.HV j t).H) (F := (R.HW j (sg0 D A)).H) (twAt D.what₂.embLL A.v0) (ph j • R.thG j t)
def LiftKerTest (R : RealDat D A Ks) (F : Face D A) (ph : Fin D.R.m → ℂ) : Prop := RatTest (cxPhase R F ph)
def LiftKerSpan (R : RealDat D A Ks) (F : Face D A) (ph : Fin D.R.m → ℂ) : Prop := KerRat (cxPhase R F ph)
def LiftBaseRat (R : RealDat D A Ks) (F : Face D A) (ph : Fin D.R.m → ℂ) : Prop :=
  LevelRat (cxPhase R F ph) false (goodLift F false)
def LiftsRational (R : RealDat D A Ks) (F : Face D A) (ph : Fin D.R.m → ℂ) : Prop :=
  (∀ j, ‖ph j‖ = 1) ∧ LiftKerTest R F ph ∧ LiftBaseRat R F ph
end GlobalTheory.IndefiniteRowSideFullHecke.GoodLiftPhase
end


