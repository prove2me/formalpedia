-- Prove2me | Definitions.hex_2f.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelDyWeights
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelDyWeights
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:16:23.165238+00:00
-- url     : https://prove2.me/theorems/2f0b8d54-e587-46a1-81a5-a2e17007bfb9
-- title:
--   Model Dy Weights
-- statement:
--   Definitions and structural lemmas for Model Dy Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ModelDyWeights.lean

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy
section Steps
variable {Ψ : Type} {p q : ℕ}
end Steps
section Main
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {n : Ψ ⊕ Ψ → ℕ}
  {A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω}
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] {x₀ : (Σ k, J₀ k) → Ω} {m : Ψ ⊕ Ψ → ℕ}
end Main
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy


