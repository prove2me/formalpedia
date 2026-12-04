-- Prove2me | Definitions.hex_b3.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ProjectiveLiftExistence
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ProjectiveLiftExistence
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:14:13.805083+00:00
-- url     : https://prove2.me/theorems/b3ce5fd7-0cc5-5f37-9fc3-b36616126539
-- title:
--   Projective Lift Existence
-- statement:
--   Definitions and structural lemmas for Projective Lift Existence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ProjectiveLiftExistence.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def projLift (R : RealDat D A Ks) (t : T) : (R.HX t).H →ₗ[ℂ] MMap (R.MY 0) :=
  postOn (R.MY 0) R.e0 ∘ₗ
    (PiTensorProduct.lift.symm : (SmT (R.MY 0) →ₗ[ℂ] (GA D (Yc D 0) → ℂ)) ≃ₗ[ℂ] MMap (R.MY 0)).toLinearMap ∘ₗ R.thDn t
def Represents (R : RealDat D A Ks) (t : T) (y : (R.HX t).H →ₗ[ℂ] R.HE.H) : Prop :=
  ∀ x, R.HE.e (y x) = postOn (R.MY 0) R.e0 (PiTensorProduct.lift.symm (R.thDn t x))
end
def ProjLiftExists : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks),
    R.toLevCh.Is A.μ0 → R.grp_record → R.models_HE →
      ∀ t : T, ∃ y : (R.HX t).H →ₗ[ℂ] R.HE.H, Represents R t y
section Basic₂
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end Basic₂
end GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence
end


