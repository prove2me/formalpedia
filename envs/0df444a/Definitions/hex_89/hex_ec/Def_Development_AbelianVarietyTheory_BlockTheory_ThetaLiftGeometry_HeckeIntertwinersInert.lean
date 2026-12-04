-- Prove2me | Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:38:06.640152+00:00
-- url     : https://prove2.me/theorems/89ecc9b9-ef6f-5816-a5f9-3b5f8dfff0e7
-- title:
--   Hecke Intertwiners Inert
-- statement:
--   Definitions and structural lemmas for Hecke Intertwiners Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/HeckeIntertwinersInert.lean

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Polynomial
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev plF (PP : Pl D.host.E) : HeightOneSpectrum (𝓞 D.host.F) := PP.under (𝓞 D.host.F)
def IsInertPl (PP : Pl D.host.E) : Prop :=
  Formalism.UG.IsInertAt D.host.F D.host.E (plF PP) PP
def LocAt (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) (x : Bridge.Gf V) : Prop :=
  ∀ v', v' ≠ v →
    ((x : GL (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E)) : Matrix (Fin V.rank) (Fin V.rank) _).map
      (Algebra.TensorProduct.map (evalV D.host.F v') (AlgHom.id D.host.F D.host.E)) = 1
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
abbrev levX (R : RealDat D A Ks) (t : T) : Subgroup (Bridge.Gf D.sp.X') := (levEnv D.sp.X' R.βX (R.datXt t)).J
def IsInertDC (R : RealDat D A Ks) (t : T) (PP : Pl D.host.E) (x : Bridge.Gf D.sp.X') (B : Finset (Bridge.Gf D.sp.X')) : Prop :=
  IsInertPl PP ∧ PP ∉ R.Sb ∧ PP ∉ R.Q t ∧ LocAt D.sp.X' (plF PP) x ∧ (∀ b ∈ B, LocAt D.sp.X' (plF PP) b) ∧
    Bridge.IsDC (levX R t) x B
abbrev InertIx (R : RealDat D A Ks) (t : T) : Type :=
  {a : Pl D.host.E × Bridge.Gf D.sp.X' × Finset (Bridge.Gf D.sp.X') // IsInertDC R t a.1 a.2.1 a.2.2}
def IsInertOp (R : RealDat D A Ks) (t : T) (i : InertIx R t) (U : Module.End ℂ (R.HX t).H) : Prop :=
  ∀ f, (R.HX t).e (U f) = Bridge.dcOp i.1.2.2 ((R.HX t).e f)
def HasResC (A : FamIn D.what₂.LL G Pl0 T D.R.m) (p : Pl0 → D.what₂.LL[X]) (x : A.ok A.μ0 × ℕ → ℂ) : Prop :=
  ∀ P : A.ok A.μ0, Col.heckePoly (A.fam.R A.μ0).n (A.fam.R A.μ0).q x P =
    (p ((A.fam.R A.μ0).pl P) * (A.fam.R A.μ0).blockProd P).map D.what₂.embLL
section Fam
variable (R : RealDat D A Ks) {I : T → Type} (lab : ∀ t, I t → InertIx R t)
  (hE : ∀ t, (A.ok t × ℕ) ⊕ I t → Module.End ℂ R.HE.H)
def IntwSplit : Prop :=
  ∀ t (i : A.ok t × ℕ) (f : (A.MtildeCSD t).Forms),
    R.Th t (R.jX t (A.heckeR t i f)) = hE t (Sum.inl i) (R.Th t (R.jX t f))
def IntwInert : Prop :=
  ∀ t (i : I t) (U : Module.End ℂ (R.HX t).H), IsInertOp R t (lab t i) U →
    R.Th t ∘ₗ U = hE t (Sum.inr i) ∘ₗ R.Th t
def Comm : Prop := Col.PairComm (hE A.μ0)
def Parts : Prop :=
  ∀ p : A.fam.base.Ix, R.EEp p = Col.eigSum (hE A.μ0) fun x => HasResC A p.1 fun i => x (Sum.inl i)
def RowsAt : Prop :=
  ∃ hE : ∀ t, (A.ok t × ℕ) ⊕ I t → Module.End ℂ R.HE.H, IntwSplit R hE ∧ IntwInert R lab hE ∧ Comm R hE ∧ Parts R hE
end Fam
def HeckeRows (R : RealDat D A Ks) : Prop := RowsAt R (I := InertIx R) fun _ i => i
def HeckeRowsSplit (R : RealDat D A Ks) : Prop := RowsAt R (I := fun _ => Empty) fun _ i => i.elim
def Statement : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A),
    R.Char F → HeckeRows R
def StatementAt (D : D7) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A),
    R.Char F → HeckeRows R
end GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
end


