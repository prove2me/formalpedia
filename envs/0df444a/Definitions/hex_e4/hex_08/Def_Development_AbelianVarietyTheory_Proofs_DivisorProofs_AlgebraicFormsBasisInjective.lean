-- Prove2me | Definitions.hex_e4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicFormsBasisInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicFormsBasisInjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T19:13:57.378175+00:00
-- url     : https://prove2.me/theorems/e408b60d-5c37-5a70-b6b1-ce5e0ca03712
-- title:
--   Algebraic Forms Basis Injective
-- statement:
--   Definitions and structural lemmas for Algebraic Forms Basis Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicFormsBasisInjective.lean

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ec.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocLenEqZero
import Definitions.hex_b0.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LidxFinite
import Definitions.hex_2d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HformSingleApply
import Definitions.hex_8a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerFurther
import Definitions.hex_a5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformScalar
import Definitions.hex_a0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerExtra
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_81.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GoodLiftPhase
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
namespace GlobalTheory.TwistPlacesObj
open GlobalTheory.QPosCompare
section Lin
variable {K X E W : Type} [Field K] [AddCommGroup X] [Module K X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {σ : K →+* ℂ} {j : X →ₛₗ[σ] E} (θ : E →ₗ[ℂ] W)
variable {G : Type} [Group G] [Fintype G] (r : Representation K G X) (ρ : G → W →ₗ[ℂ] W)
end Lin
section Block
open Formalism.DivisionValues Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
  {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {σ : K →+* ℂ} {j : B.S.Forms →ₛₗ[σ] E} (θ : E →ₗ[ℂ] W)
  (ρ : G → W →ₗ[ℂ] W)
end Block
section Content
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree.DepthCond GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample
end Content
section Real
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
def EquivAt (i : Fin D.R.m) (t : T) : Prop :=
  ∃ ρ, GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.IsActV R i t ρ ∧ GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.Commutes ρ (R.gW i (sg0 D A)) (R.thG i t)
def TestAt (i : Fin D.R.m) (t : T) : Prop :=
  ∃ (n : ℕ) (l : Fin n → ((R.toCx F).W i →ₗ[ℂ] ℂ)), (∀ w : (R.toCx F).W i, (∀ k, l k w = 0) → w = 0) ∧
    ∀ (x : A.fam.amb.FL i t) (k : Fin n), ∃ a : D.what₂.LL, l k ((R.toCx F).θ' i t ((R.toCx F).jL i t x)) = A.v0.embedding a
def BaseRatAt (i : Fin D.R.m) (t : T) : Prop :=
  ∀ x ∈ GlobalTheory.IndefiniteRowSideFullHecke.GoodLiftPhase.goodLift F false i t, ∃ y : Fin ((R.toCx F).dW false i) → D.what₂.LL,
    (R.toCx F).θ' i t ((R.toCx F).jL i t x) = (R.toCx F).w0C false i (cpt A.v0.embedding y)
variable {R F}
open GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample
def withTuples (R : RealDat D A Ks) (μ : HeightOneSpectrum (𝓞 D.what₂.LL) → T)
    (S : Finset (HeightOneSpectrum (𝓞 D.what₂.LL))) : RealDat D A Ks := { R with mu := μ, twPl := S }
end Real
end GlobalTheory.TwistPlacesObj
end


