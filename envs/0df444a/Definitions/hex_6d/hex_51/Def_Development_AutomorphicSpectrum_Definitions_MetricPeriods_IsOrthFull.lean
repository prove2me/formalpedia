-- Prove2me | Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
-- name    : Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:14:43.312358+00:00
-- url     : https://prove2.me/theorems/6d512692-5a04-59cb-a16a-ace01c3d2d24
-- title:
--   Is Orth Full
-- statement:
--   Definitions and structural lemmas for Is Orth Full, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/IsOrthFull.lean

import Mathlib
import Definitions.hex_e0.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_HeightsSetAll
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt
variable {K : Type} [Field K] [NumberField K]
def sqAt (E : HermitianBundle.{0} K) (σ : K →+* ℂ) (x : Fibre σ E.carrier) : ℝ :=
  ((E.metric.form σ).inner x x).re
def OrthAt (E : HermitianBundle.{0} K) (F F' : Submodule (𝓞 K) E.carrier) : Prop :=
  ∀ (σ : K →+* ℂ), ∀ x ∈ F, ∀ y ∈ F',
    (E.metric.form σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 K] x) ((1 : ComplexAt σ) ⊗ₜ[𝓞 K] y) = 0
structure SatFlag (E : HermitianBundle.{0} K) (r : ℕ) where

  F : Fin (r + 1) → Submodule (𝓞 K) E.carrier
  mono : Monotone F
  sat : ∀ i, E.Saturated (F i)
  rank : ∀ i, E.rank (F i) = i
namespace SatFlag
variable {E : HermitianBundle.{0} K} {r : ℕ}
def top (A : SatFlag E r) : Submodule (𝓞 K) E.carrier := A.F (Fin.last r)
def grDeg (A : SatFlag E r) (i : Fin r) : ℝ := E.normDegree (A.F i.succ) - E.normDegree (A.F i.castSucc)
end SatFlag
structure FlagPair (E : HermitianBundle.{0} K) (Ψ : Type) (j k : ℕ) where

  W : Ψ → SatFlag E j

  S : Ψ → SatFlag E k
namespace FlagPair
variable {E : HermitianBundle.{0} K} {Ψ : Type} [Fintype Ψ] {j k : ℕ}
def lamDeg (A : FlagPair E Ψ j k) (lam : Ψ → Fin (j + k) → ℝ) : ℝ :=
  ∑ τ, (-(∑ i : Fin j, lam τ (Fin.castAdd k i) * (A.W τ).grDeg i) +
    ∑ i : Fin k, lam τ (Fin.natAdd j i) * (A.S τ).grDeg i.rev)
def flatDeg (A : FlagPair E Ψ j k) (τ : Ψ) : ℝ := E.normDegree (A.W τ).top - E.normDegree (A.S τ).top
def part (A : FlagPair E Ψ j k) : Ψ ⊕ Ψ → Submodule (𝓞 K) E.carrier :=
  Sum.elim (fun τ => (A.W τ).top) (fun τ => (A.S τ).top)
def IsOrthFull (A : FlagPair E Ψ j k) : Prop :=
  (∀ a b, a ≠ b → OrthAt E (A.part a) (A.part b)) ∧ Fintype.card Ψ * (j + k) = Module.finrank (𝓞 K) E.carrier
end FlagPair
end GlobalTheory.CompanionTheory.Ar


