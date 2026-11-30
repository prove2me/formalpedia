-- Prove2me | Definitions.hex_e2.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PartialLFunctionCharacter
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PartialLFunctionCharacter
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:01:05.301694+00:00
-- url     : https://prove2.me/theorems/e21d6f82-a996-50b0-b338-fd052819e56f
-- title:
--   Partial LFunction Character
-- statement:
--   Definitions and structural lemmas for Partial LFunction Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PartialLFunctionCharacter.lean

import Mathlib
import Definitions.hex_c0.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NotRootUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult IsDedekindDomain NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter
variable {D : D7}
def TrivialOnF (χ : (AE D)ˣ →* Circle) : Prop := ∀ a : (AF D.host.F)ˣ, χ (idF D a) = 1
def lPartial (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) (χ : (AE D)ˣ →* Circle) (s : ℂ) : ℂ :=
  ∏' P : {P : HeightOneSpectrum (𝓞 D.host.E) // OffS D S P}, Mi.lfac χ P.1 s
def IsPartialL (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) (χ : (AE D)ˣ →* Circle) (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧ ∀ s : ℂ, 1 < s.re →
    HasProd (fun P : {P : HeightOneSpectrum (𝓞 D.host.E) // OffS D S P} => Mi.lfac χ P.1 s) (Λ s)
def IsFiniteL (χ : (AE D)ˣ →* Circle) (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧ ∀ s : ℂ, 1 < s.re →
    HasProd (fun P : HeightOneSpectrum (𝓞 D.host.E) => Mi.lfac χ P s) (Λ s)
def PosUpTo (t : ℕ) (Λ : ℂ → ℂ) : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ t → (Λ n).im = 0 ∧ 0 < (Λ n).re
def HeckeRatioPos (D : D7) : Prop :=
  ∀ μ μ' : (AE D)ˣ →* Circle, IsHeckeChar D μ → IsHeckeChar D μ' → TrivialOnF μ → TrivialOnF μ' →
    (∃ (τ : D.what₂.Tau) (e e' : ℚ), HasInfExp D μ τ (-e) ∧ HasInfExp D μ' τ (-e') ∧ e ≠ e') →
    ∀ t : ℕ,
      (∃ Λ : ℂ → ℂ, IsFiniteL (μ * μ'⁻¹) Λ ∧ PosUpTo t Λ) ∧
      ∀ S : Finset (HeightOneSpectrum (𝓞 D.host.F)), ∃ Λ : ℂ → ℂ, IsPartialL S (μ * μ'⁻¹) Λ ∧ PosUpTo t Λ
example (P : HeightOneSpectrum (𝓞 D.host.E)) : OffS D ∅ P := fun _ h => absurd h (Finset.notMem_empty _)
end GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter
end


