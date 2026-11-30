-- Prove2me | Definitions.hex_a2.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_TBound
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_TBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:41:57.779455+00:00
-- url     : https://prove2.me/theorems/a2083a04-4db2-5a4b-9925-b0a6391e74ba
-- title:
--   TBound
-- statement:
--   Definitions and structural lemmas for TBound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/GrowthWeightBounds/TBound.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Rg.BcB.F.FrE
abbrev Tup {ι : Type} (H : ι → Type) [∀ s, NormedAddCommGroup (H s)] [∀ s, InnerProductSpace ℂ (H s)] [∀ s, CompleteSpace (H s)]
    (J : Type) : Type := (∀ s, H s →L[ℂ] H s) × (J → ℂ) × ℂ
def TBound {ι : Type} [Fintype ι] {H : ι → Type} [∀ s, NormedAddCommGroup (H s)] [∀ s, InnerProductSpace ℂ (H s)]
    [∀ s, CompleteSpace (H s)] {J Γ : Type} [Fintype J] (gen : Γ → Tup H J) (V : ∀ s, Submodule ℂ (H s))
    (X : ∀ s, H s →L[ℂ] H s) : Prop :=
  ∃ ρ : ℝ, ∀ a ∈ StarAlgebra.adjoin ℂ (Set.range gen), ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (N : ℕ), ∀ᶠ k : ℕ in Filter.atTop,
    ‖a.2.2‖ ^ k ≤ C * (1 + k) ^ N * (∑ s, ‖((X s * a.1 s) ^ k) ∘L (V s).subtypeL‖ + ∑ j, (ρ * ‖a.2.1 j‖) ^ k) + C * ε ^ k
def TChar {ι : Type} {H : ι → Type} [∀ s, NormedAddCommGroup (H s)] [∀ s, InnerProductSpace ℂ (H s)]
    [∀ s, CompleteSpace (H s)] {J Γ : Type} (gen : Γ → Tup H J) (V : ∀ s, Submodule ℂ (H s)) (X : ∀ s, H s →L[ℂ] H s) (s : ι) :
    Prop :=
  ∃ χ : StarAlgebra.adjoin ℂ (Set.range (fun x => (gen x).1 s) ∪ {star (X s) * X s}) →⋆ₐ[ℂ] ℂ,
    (∀ y, ‖χ y‖ ≤ ‖(y : H s →L[ℂ] H s) ∘L (V s).subtypeL‖) ∧
    (∀ x, χ ⟨(gen x).1 s, StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨x, rfl⟩)⟩ = (gen x).2.2) ∧
    χ ⟨star (X s) * X s, StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl)⟩ ≠ 0
def AbsD : Prop := ∀ (ι : Type) [Fintype ι] (H : ι → Type) [∀ s, NormedAddCommGroup (H s)] [∀ s, InnerProductSpace ℂ (H s)]
  [∀ s, CompleteSpace (H s)] (J Γ : Type) [Fintype J] (gen : Γ → Tup H J) (V : ∀ s, Submodule ℂ (H s)) (X : ∀ s, H s →L[ℂ] H s),
  (∀ s, IsClosed (V s : Set (H s))) → (∀ x y s, Commute ((gen x).1 s) ((gen y).1 s) ∧ Commute ((gen x).1 s) (star ((gen y).1 s))) →
  (∀ x s, Commute (X s) ((gen x).1 s) ∧ Commute (X s) (star ((gen x).1 s))) →
  (∀ s, ∀ v ∈ V s, (∀ x, (gen x).1 s v ∈ V s ∧ star ((gen x).1 s) v ∈ V s) ∧ X s v ∈ V s ∧ star (X s) v ∈ V s) →
  TBound gen V X → (∃ j, ∀ x, (gen x).2.1 j = (gen x).2.2) ∨ ∃ s, TChar gen V X s
end PositivityTheory.Rg.BcB.F.FrE
end


