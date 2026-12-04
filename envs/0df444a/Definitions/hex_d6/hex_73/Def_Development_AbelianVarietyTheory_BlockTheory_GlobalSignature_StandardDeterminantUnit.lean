-- Prove2me | Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:07:45.611155+00:00
-- url     : https://prove2.me/theorems/d673889e-38df-59c0-83cc-12849dbf0f86
-- title:
--   Standard Determinant Unit
-- statement:
--   Definitions and structural lemmas for Standard Determinant Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StandardDeterminantUnit.lean

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit
open Formalism.L2.Col
section Generic
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def StdAtAll (d : DecoSet E n ST SG) : Prop :=
  ∀ P ∈ ST, d.1.at P = stdAt E n P
def DetUnitAt (d : DecoSet E n ST SG) (Q : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ g : Sp E n ≃ₗ[E] Sp E n, (∀ x : Sp E n, g x ∈ d.1.at Q ↔ x ∈ stdAt E n Q) →
    Q.valuation E (LinearMap.det (g : Sp E n →ₗ[E] Sp E n)) = 1
def SplitNonConj (ST : Finset (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ P ∈ ST, ∀ Q ∈ ST, Q ≠ conjPrime₂ P
variable (E n ST SG) in

def HasStdReps : Prop :=
  ∀ d : DecoSet E n ST SG, ∃ ga : UF E n, StdAtAll (((ga, 1) : UF E n × GLG E n SG) • d)
variable (E n ST SG) in

def StdDetUnit : Prop :=
  ∀ d : DecoSet E n ST SG, StdAtAll d → ∀ P ∈ ST, DetUnitAt d P ∧ DetUnitAt d (conjPrime₂ P)
end Generic
def Representatives : Prop :=
  ∀ (X : Fields), X.Ok → ∀ (Pr : Primes X), Pr.Ok → ∀ (u : Pr.Word) (n : ℕ) (SG : Finset (HeightOneSpectrum (𝓞 X.E)))
    (d : DecoSet X.E n (Pr.vT u) SG), ∃ ga : UF X.E n, ∀ P ∈ Pr.vT u,
      ((((ga, 1) : UF X.E n × GLG X.E n SG) • d).1.at P = stdAt X.E n P)
def RepresentativesDet : Prop :=
  ∀ (X : Fields), X.Ok → ∀ (Pr : Primes X), Pr.Ok → ∀ (u : Pr.Word) (n : ℕ) (SG : Finset (HeightOneSpectrum (𝓞 X.E))),
    StdDetUnit X.E n (Pr.vT u) SG
def RepresentativesSplit : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ) (ST SG : Finset (HeightOneSpectrum (𝓞 E))),
    SplitNonConj ST → HasStdReps E n ST SG
end GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit


