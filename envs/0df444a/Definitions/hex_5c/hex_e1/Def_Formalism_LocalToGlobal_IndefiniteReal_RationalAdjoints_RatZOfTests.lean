-- Prove2me | Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:51:18.599233+00:00
-- url     : https://prove2.me/theorems/5ce10cb9-941c-5ed5-a275-f47dbdacf790
-- title:
--   Rat ZOf Tests
-- statement:
--   Definitions and structural lemmas for Rat ZOf Tests, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalAdjoints/RatZOfTests.lean

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped InnerProductSpace
noncomputable section
namespace Formalism.IndefR.Rat
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Cx.CxData
section Defs
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
def RowTest : Prop :=
  ∃ (N : ℕ) (ψ : Fin N → Module.Dual ℂ X.EE), (∀ e, (∀ i, ψ i e = 0) → e = 0) ∧
    ∀ t i (x : A.FR t), ψ i (X.Θ t (X.jR t x)) ∈ Set.range Bs.v0.embedding
def LiftTest : Prop :=
  ∀ j, ∃ (N : ℕ) (ψ : Fin N → Module.Dual ℂ (X.W j)), (∀ w, (∀ i, ψ i w = 0) → w = 0) ∧
    ∀ t i (x : A.FL j t), ψ i (X.θ' j t (X.jL j t x)) ∈ Set.range Bs.v0.embedding
def LiftTestB (b : Bool) : Prop :=
  ∀ j, ∃ (N : ℕ) (ψ : Fin N → Module.Dual ℂ (X.W j)), (∀ w, (∀ i, ψ i w = 0) → w = 0) ∧
    (∀ t i (x : A.FL j t), ψ i (X.θ' j t (X.jL j t x)) ∈ Set.range Bs.v0.embedding) ∧
    ∀ i (k : Fin (X.dW b j)), ψ i (X.w0C b j (Pi.single k 1)) ∈ Set.range Bs.v0.embedding
def perpR (cv : CrdV A) (t : Bs.Tup) (S : Submodule K (A.FR t)) : Submodule K (A.FR t) :=
  ⨅ x ∈ S, LinearMap.ker (cv.hR t x)
def perpL (cv : CrdV A) (j : Bs.J) (t : Bs.Tup) (S : Submodule K (A.FL j t)) : Submodule K (A.FL j t) :=
  ⨅ x ∈ S, LinearMap.ker (cv.hL j t x)
end Defs
def PerpRatR : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) (cv : CrdV A),
    X.KFormR → X.JIsoR cv → ∀ t (S : Submodule K (A.FR t)),
      Submodule.span ℂ (X.jR t '' (perpR cv t S : Set (A.FR t))) =
        (Submodule.span ℂ (X.jR t '' (S : Set (A.FR t))))ᗮ
def PerpRatL : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) (cv : CrdV A),
    X.KFormL → X.JIsoL cv → ∀ j t (S : Submodule K (A.FL j t)),
      Submodule.span ℂ (X.jL j t '' (perpL cv j t S : Set (A.FL j t))) =
        (Submodule.span ℂ (X.jL j t '' (S : Set (A.FL j t))))ᗮ
def RatZOfTests : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) (cv : CrdV A),
    X.KFormR → X.KFormL → X.JIsoR cv → X.JIsoL cv → RowTest X → LiftTest X → X.RatZ
def RatMuOfRowTest : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
    {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool), RowTest X → X.H2 cr b → X.RATmu cr b
def RatThOfLiftTest : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
    {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool),
    LiftTestB X b → X.H5 cr b → X.KForm b → X.EWnorm b → 0 < X.nP b → X.RATth cr b
end Formalism.IndefR.Rat


