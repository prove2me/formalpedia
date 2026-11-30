-- Prove2me | Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:27:21.162144+00:00
-- url     : https://prove2.me/theorems/f0d833b1-be35-5588-ada7-cb3fd809ea33
-- title:
--   Hol Value At Integral Of Expansion
-- statement:
--   Definitions and structural lemmas for Hol Value At Integral Of Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DefDoubling
open MeasureTheory Filter Topology Set GlobalTheory.Eis GlobalTheory.Cont GlobalTheory.Doubling GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
section Unfold
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {Γ : Subgroup G} [Countable Γ]
  {μ : Measure G} [μ.IsMulLeftInvariant] {𝓕 : Set G}
end Unfold
section Dbl
variable {G G₂ : Type} [Group G] [Group G₂] (i : G × G →* G₂) {P Γ₂ : Subgroup G₂} {Γ : Subgroup G} {r : Γ → Γ₂}
variable [MeasurableSpace G] [MeasurableMul G] [Countable Γ] {μ : Measure G} [μ.IsMulLeftInvariant] {𝓕 : Set G}
end Dbl
section Passage
variable {s₀ : ℂ}
end Passage
section Expansion
variable {G₂ : Type} [Group G₂] {P Γ₂ K : Subgroup G₂} {ι : Type} [Fintype ι] {kk : ι → G₂} {c : ι → G₂ → ℂ}
end Expansion
section Cover
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {Γ K : Subgroup G} [Countable Γ]
end Cover
end GlobalTheory.DefDoubling


