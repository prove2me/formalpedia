-- Prove2me | Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:49:52.279699+00:00
-- url     : https://prove2.me/theorems/03bb93b6-fa49-522b-b789-0e75f2d58c9e
-- title:
--   Split Det Of Split Determines
-- statement:
--   Definitions and structural lemmas for Split Det Of Split Determines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitDetOfSplitDetermines.lean

import Mathlib
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_33.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisedDualSystem
import Definitions.hex_94.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BaseSetLabels
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev IsDedekindDomain NumberField Polynomial
open scoped Pointwise
namespace GlobalTheory.PartsCompare
open GlobalTheory.IndefiniteRowSideFullHecke
section Poly
variable {K L : Type} [Field K] [Field L]
end Poly
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def DualPol (R : RealDat D A Ks) (c : PolarisedDualSystem.Sys D) : Prop :=
  ∀ P ∈ A.ok A.μ0, (PolarisedDualSystem.polAt R (PolarisedDualSystem.dualSys c) P).coeff 0 = 1 ∧
    PolarisedDualSystem.polAt R c P = dualPoly ((A.q P : ℂ) ^ (D.R.r - 1)) (PolarisedDualSystem.polAt R (PolarisedDualSystem.dualSys c) P)
def CentralRel (R : RealDat D A Ks) (c : PolarisedDualSystem.Sys D) : Prop :=
  ∀ P ∈ A.ok A.μ0, c (R.pl P) (splitLab D.R.r 0) = 1 ∧ ∀ k ≤ D.R.r,
    c (R.pl P) (splitLab D.R.r D.R.r) * c (R.pl P) (dualLab (splitLab D.R.r k)) = c (R.pl P) (splitLab D.R.r (D.R.r - k))
section Label
variable {R : RealDat D A Ks} {F : Face D A} {s : ℕ} (hs : A.fam.Ok s) (h : R.Char F)
include hs h
variable {X : DivX D} {E : EigIdx D X} {sys : E.Pi → PolarisedDualSystem.Sys D} {jE : D.what₂.EE →ₗ[ℂ] R.HE.H}
  {jW : ∀ i : Fin D.R.m, D.what₂.Mj ((i : ℕ) + 1) →ₗ[ℂ] (R.HW i (sg0 D A)).H}
end Label
def SameIndex (R : RealDat D A Ks) (F : Face D A) : Prop :=
  ∀ c, PolarisedDualSystem.Occ R c ↔ ∃ i, BaseSetLabels.OccW R (PolarisedDualSystem.badF R) i (BaseSetLabels.conjugateBaseLevel R F) c
section Ties
variable {R : RealDat D A Ks} {F : Face D A} {X : DivX D} {E : EigIdx D X} {sys : E.Pi → PolarisedDualSystem.Sys D}
  {jE : D.what₂.EE →ₗ[ℂ] R.HE.H} {jW : ∀ i : Fin D.R.m, D.what₂.Mj ((i : ℕ) + 1) →ₗ[ℂ] (R.HW i (sg0 D A)).H}
end Ties
def PartsStAt (R : RealDat D A Ks) (F : Face D A) {X : DivX D} (E : EigIdx D X) : Prop :=
  ∀ (s : ℕ) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) (eig : E.Pi → BaseSetLabels.Eig D) (jE : D.what₂.EE →ₗ[ℂ] R.HE.H)
    (jW : ∀ i : Fin D.R.m, D.what₂.Mj ((i : ℕ) + 1) →ₗ[ℂ] (R.HW i (sg0 D A)).H),
    A.fam.Ok s → R.Char F → BaseSetLabels.Tied R F S E eig jE jW → BaseSetLabels.PartsAt R E eig jE jW
def Bridge (R : RealDat D A Ks) (F : Face D A) : Prop :=
  ∀ s : ℕ, A.fam.Ok s → R.Char F → SameIndex R F ∧ ∀ c, PolarisedDualSystem.Occ R c → CentralRel R c
def SplitDetRow (R : RealDat D A Ks) (F : Face D A) : Prop :=
  ∀ s : ℕ, A.fam.Ok s → R.Char F → PolarisedDualSystem.SplitDet R
def TieExists (R : RealDat D A Ks) (F : Face D A) {X : DivX D} (E : EigIdx D X) : Prop :=
  ∃ S eig jE jW, BaseSetLabels.Tied R F S E eig jE jW
section Main
variable {R : RealDat D A Ks} {F : Face D A} {X : DivX D} {E : EigIdx D X}
end Main
end GlobalTheory.PartsCompare
end


