-- Prove2me | Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:51:45.963898+00:00
-- url     : https://prove2.me/theorems/a0c0cd9a-cc63-5133-96ee-e9f69c31ad0d
-- title:
--   Trivial Of Density One
-- statement:
--   Definitions and structural lemmas for Trivial Of Density One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TrivialOfDensityOne.lean

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.TrivialOfDensityOneCharacters
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
variable {L : Type} [Field L] [NumberField L]
def IsUnitaryChar (χ : Ideles L →* ℂˣ) : Prop := ∀ x : Ideles L, ‖((χ x : ℂˣ) : ℂ)‖ = 1
def ValueOneAt (χ : Ideles L →* ℂˣ) (P : HeightOneSpectrum (𝓞 L)) : Prop :=
  UnrAt χ P ∧ ∀ ϖ : (P.adicCompletion L)ˣ,
    Valued.v (ϖ : P.adicCompletion L) = WithZero.exp (-1 : ℤ) → χ (localIdele L P ϖ) = 1
def TrivialOfDensityOneAt (L : Type) [Field L] [NumberField L] : Prop :=
  ∀ χ : Ideles L →* ℂˣ, IsHeckeChar L χ → IsUnitaryChar χ →
    ∀ S : Set (HeightOneSpectrum (𝓞 L)), NumberField.Set.HasDirichletDensity S 1 →
      (∀ P ∈ S, ValueOneAt χ P) → χ = 1
def TrivialOfDensityOne : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], TrivialOfDensityOneAt L
end GlobalTheory.IndefiniteRowSideFullHecke.TrivialOfDensityOneCharacters


