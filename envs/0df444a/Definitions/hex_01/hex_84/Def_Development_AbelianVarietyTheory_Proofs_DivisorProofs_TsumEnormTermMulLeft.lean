-- Prove2me | Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumEnormTermMulLeft
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumEnormTermMulLeft
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T02:38:22.491698+00:00
-- url     : https://prove2.me/theorems/0184d7f2-5f4b-56c7-a6f5-48db3929d04a
-- title:
--   Tsum Enorm Term Mul Left
-- statement:
--   Definitions and structural lemmas for Tsum Enorm Term Mul Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumEnormTermMulLeft.lean

import Mathlib
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_00.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateEqSumOfIsKFinite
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
section Main
variable {G G₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  {i : G × G →* G₂} {P Γ₂ K₂ : Subgroup G₂} {Γ K : Subgroup G} [Countable Γ] {r : Γ → Γ₂}
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {𝓕 : Set G} {A : Finset G}
  {ι : Type} [Fintype ι] {kk : ι → G₂} {cc : ι → G₂ → ℂ}
end Main
section Flat
variable {G G₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  {i : G × G →* G₂} {P Γ₂ K₂ : Subgroup G₂} {Γ K : Subgroup G} [Countable Γ] {r : Γ → Γ₂}
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {𝓕 : Set G} {A : Finset G}
  {δ : P →* ℝ≥0} {χ : P →* Circle} {f : G₂ → ℂ} {ρ s₀ : ℂ}
end Flat
end GlobalTheory.DefDoubling


