-- Prove2me | solution 1 for SheetDecomposition.ValEq.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:27.605127+00:00
-- url     : https://prove2.me/submissions/54f98bc4-59f7-48f6-ba6e-6e83a519062b

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_36.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI.I4
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)] {K'' : Type} [Fintype K''] {ι'' : K'' → Type}
  [∀ b, Fintype (ι'' b)]
open SheetDecomposition.ValEq
variable {y : (Σ b, ι b) → Ω} {y' : (Σ b, ι' b) → Ω} {y'' : (Σ b, ι'' b) → Ω}
namespace SheetDecomposition.ValEq
theorem _root_.solution {a : K → ℤ} {a' : K' → ℤ} {a'' : K'' → ℤ} (h : ValEq k y a y' a') (h' : ValEq k y' a' y'' a'') :
    ValEq k y a y'' a'' := by
  obtain ⟨ρ, h0, h⟩ := h
  obtain ⟨ρ', h0', h'⟩ := h'
  exact ⟨ρ * ρ', mul_ne_zero h0 h0', fun O hO => by rw [h O hO, h' O hO, map_mul, mul_assoc]⟩
end SheetDecomposition.ValEq
