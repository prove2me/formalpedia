-- Prove2me | Definitions.hex_3d.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LocalDataValues
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LocalDataValues
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:16:23.710321+00:00
-- url     : https://prove2.me/theorems/3d6c3dca-e314-5433-b936-22496d1ef591
-- title:
--   Local Data Values
-- statement:
--   Definitions and structural lemmas for Local Data Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/LocalDataValues.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
namespace GlobalTheory.IndefiniteRowSideFullHecke.LocalDataValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def IsLocalAt (V : HSp D) (PP : Pl D.host.E) (x : Bridge.Gf V) : Prop :=
  ∃ (e : AE D) (g : GA D V), Formalism.L2.NTheta.IsIdemAt e PP ∧ g ∈ GfC V ∧ SuppAt e V g ∧ x = (finHom V).rangeRestrict g
def IsCosetSys (V : HSp D) (J : Subgroup (Bridge.Gf V)) (PP : Pl D.host.E) (k : ℕ) (S : Finset (Bridge.Gf V)) : Prop :=
  ∃ α : GA D V, IsHeckeAt V PP k α ∧ Bridge.IsDC J ((finHom V).rangeRestrict α) S ∧ ∀ a ∈ S, IsLocalAt V PP a
def IsUnifIdele (PP : Pl D.host.E) (x : (AE D)ˣ) : Prop :=
  ∃ (e : AE D) (ϖ : 𝓞 D.host.E), Formalism.L2.NTheta.IsIdemAt e PP ∧ ϖ ∈ PP.asIdeal ∧ ϖ ∉ PP.asIdeal ^ 2 ∧
    (x : AE D) = Formalism.L2.JoinChr.locE D e (ϖ : D.host.E)
def coefB (μ η : (AE D)ˣ →* Circle) (PP : Pl D.host.E) (x : (AE D)ˣ) : ℂ :=
  ((μ x : Circle) : ℂ) * (((η x : Circle) : ℂ))⁻¹ * ((Real.sqrt (Nat.card (kP PP) : ℝ) : ℝ) : ℂ)
def ScalarsIn (μ η : (AE D)ˣ →* Circle) (PP : Pl D.host.E) {K : Type} [Field K] (σ : K →+* ℂ) : Prop :=
  ∀ x : (AE D)ˣ, IsUnifIdele PP x → ((μ x : Circle) : ℂ) ∈ σ.range ∧ coefB μ η PP x ∈ σ.range
def embKs (D : D7) (Ks : Type) [Field Ks] [Algebra Ks D.what₂.LL] : Ks →+* ℂ :=
  D.what₂.embLL.comp (algebraMap Ks D.what₂.LL)
def RationalCharacterValues (C : Formalism.L2.Host.CharFrame D) {K : Type} [Field K] (σ : K →+* ℂ) : Prop :=
  (∀ j, (C.mu0 j).ValuesIn 0 σ) ∧ C.eta.ValuesIn (1 / 2) σ
section Stmt
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
abbrev levV (i : Fin D.R.m) (t : T) : Subgroup (Bridge.Gf (Vc D i)) := (levEnv (Vc D i) (R.βV i) (R.datVt i t)).J
def ratForm (i : Fin D.R.m) (t : T) (x : A.fam.amb.FL i t) : Bridge.Gf (Vc D i) → (R.cV i).W :=
  (R.HV i t).e (R.jV i t x)
def KeepsAt (i : Fin D.R.m) (t : T) (PP : Pl D.host.E) (k : ℕ) : Prop :=
  ∃ TV : Module.End D.what₂.LL (A.fam.amb.FL i t), ∀ S, IsCosetSys (Vc D i) (levV R i t) PP k S →
    ∀ x, ratForm R i t (TV x) = Bridge.dcOp S (ratForm R i t x)
def KeepsRational : Prop :=
  ∀ (i : Fin D.R.m) (t : T), ∀ P ∈ A.ok t, ∀ k ≤ (Vc D i).rank, KeepsAt R i t (R.pl P) k
def ScalarsLL : Prop :=
  ∀ (i : Fin D.R.m) (t : T), ∀ P ∈ A.ok t, ScalarsIn (R.mu0 ((i : ℕ) + 1)) R.eta (R.pl P) D.what₂.embLL
def ScalarsKs : Prop :=
  ∀ (i : Fin D.R.m) (t : T), ∀ P ∈ A.ok t, ScalarsIn (R.mu0 ((i : ℕ) + 1)) R.eta (R.pl P) (embKs D Ks)
def TransferRational : Prop :=
  KeepsRational R ∧ ScalarsLL R ∧ (RationalCharacterValues R.C (embKs D Ks) → ScalarsKs R)
def LocalDataExist : Prop :=
  ∀ (i : Fin D.R.m) (t : T), ∀ P ∈ A.ok t,
    (∀ k ≤ (Vc D i).rank, ∃ S, IsCosetSys (Vc D i) (levV R i t) (R.pl P) k S) ∧ ∃ x, IsUnifIdele (R.pl P) x
def ScalarsTupleLL : Prop :=
  ∀ (i : Fin D.R.m) (t : T), ∀ P ∈ A.ok t, ScalarsIn (R.toLevCh.mu t ((i : ℕ) + 1)) R.eta (R.pl P) D.what₂.embLL
variable {R}
end Stmt
def TransferRationalAll : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A),
    R.Char F → TransferRational R
end GlobalTheory.IndefiniteRowSideFullHecke.LocalDataValues
end


