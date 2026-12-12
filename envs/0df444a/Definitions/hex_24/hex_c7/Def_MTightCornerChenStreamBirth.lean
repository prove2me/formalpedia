-- Prove2me | Definitions.hex_24.hex_c7.Def_MTightCornerChenStreamBirth
-- name    : MTightCornerChenStreamBirth
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:07:13.673551+00:00
-- url     : https://prove2.me/theorems/24c71f45-2483-53b8-9a91-6e449c4bf516
-- title:
--   Matroid prophet module Submission.TightCorner.ChenStreamBirth
-- statement:
--   Module `Submission.TightCorner.ChenStreamBirth` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenStreamBirth.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_3b.hex_5b.Def_MOAIProbabilityMatroidProphetResidualEncoding

/-! The two-stream residual identity without the old counting family. Marks depend
on the stage, not the internal ordering, so the generator block may be ordered by
label in the second stream for the exact-record score schedule. -/

namespace TightCorner
open Set Finset OAI.MatroidProphet.Pivots

/-- The pivot of a label in *any* chronological refinement of the stages has the
mark of its birth stage. This does not assume the upstream `blockTime` tie-break. -/
theorem chen_pivot_mark_of_stage_order
    {α A T : Type*} [Fintype α] [LinearOrder α] [Fintype A] [Fintype T] [LinearOrder T]
    {n : ℕ} (M : Matroid α) (F : T → Set α) (a : A → α) (τ : A → T)
    (test : Fin n → α) (mark : T → Bool) (time : BlockOld F ⊕ A → ℕ)
    (hchron : ∀ p q, blockStage F τ p < blockStage F τ q → time p < time q)
    (i : Fin n) (o : BlockOld F ⊕ A) (hp : IsPivot M (blockLabel F a) time (test i) o) :
    mark (blockStage F τ o) = true ↔ i ∈ blockBirthPattern M F a τ test mark := by
  classical
  have hb : test i ∈ M.closure (blockPrefix F a τ (blockStage F τ o)) ∧
      test i ∉ M.closure (blockBefore F a τ (blockStage F τ o)) := by
    constructor
    · apply M.closure_subset_closure (Set.image_mono ?_) hp.1
      intro p ht
      exact le_of_not_gt (fun hs => not_lt_of_ge ht (hchron o p hs))
    · intro h
      exact hp.2 (M.closure_subset_closure (Set.image_mono (fun p hs => hchron p o hs)) h)
  simp only [blockBirthPattern, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨blockStage F τ o, h, hb⟩
  · rintro ⟨k, hk, hb'⟩
    rw [block_birth_unique M F a τ hb hb']
    exact hk

/-- Separate the exact residual identity from the upstream free-movable-mark counting
bound. The old bound is too expensive at the record parameters; the identity itself
is still valid with the retained-role affine counting argument. -/
theorem chen_integerResidual_eq_two_birth_patterns
    {α G Z : Type*} [Fintype α] [LinearOrder α] [Fintype G] [Fintype Z] {n : ℕ}
    (M : Matroid α) (hE : M.E = Set.univ) (F : ℤ → Set α) (hF : Monotone F)
    (a : ℤ) (hFe : ∀ k < a, F k = M.closure ∅) (ε : Fin 2)
    (K : ParityWindow a ε → Set α) (hK : ∀ b, K b ⊆ F b.val.val)
    (g : G → α) (ν : G → ℤ) (hν : ∀ i, a ≤ ν i ∧ ν i ≤ 0)
    (z : Z → α) (β : Z → ParityWindow a ε)
    (hz : ∀ w, z w ∈ generatedPath M F g ν (β w).val.val) (test : Fin n → α) :
    blockBirthPattern M (fun k : IntWindow a => F k.val) g (windowPlacement a ν hν)
        test (validBirthMark a ε) ∩
      blockBirthPattern M (phaseOld (fun b : ParityWindow a ε => F b.val.val) K)
        (Sum.elim g z) (phasePlacement (parityPlacement a ε ν hν) β) test (fun p => (ofLex p).2) =
      integerResidual M (generatedPath M F g ν) test a ε K z β := by
  classical
  let FP := fun t : ParityWindow a ε => F t.val.val
  let θ := parityPlacement a ε ν hν
  let first := blockBirthPattern M (fun k : IntWindow a => F k.val) g (windowPlacement a ν hν)
    test (validBirthMark a ε)
  let P := integerBirthLayer (generatedPath M F g ν) test a ε
  have hz' (w) : z w ∈ upperPath M FP g θ (β w) := by
    rw [parity_upperPath]
    exact hz w
  have hfirst : ∀ f, f ∈ first ↔ ∃ b, f ∈ P b :=
    first_integer_pattern M hE F hF a hFe ε g ν hν test
  have hP (b) (f) (hf : f ∈ P b) :
      test f ∈ upperPath M FP g θ b ∧ test f ∉ lowerPath M FP g θ b := by
    have hv : a + 2 ≤ b.val.val ∧ b.val.val ≤ 0 ∧
        test f ∈ generatedPath M F g ν b.val.val ∧
        test f ∉ generatedPath M F g ν (b.val.val - 1) := by
      simpa [P, integerBirthLayer] using hf
    rw [parity_upperPath, parity_lowerPath M hE F hF a hFe]
    exact ⟨hv.2.2.1, fun he => hv.2.2.2 (generatedPath_mono M F hF g ν (by omega) he)⟩
  have hinter := first_inter_phase_eq_residual M hE FP K (fun _ _ h => hF h)
    hK g z θ β hz' test P first hfirst hP
  refine hinter.trans ?_
  ext f
  simp only [residualOfLayers, integerResidual, Finset.mem_filter, Finset.mem_univ, true_and,
    P, FP, θ, parity_lowerPath M hE F hF a hFe]

/-- The positive pivots of two independently ordered streams encode exactly
one residual. In particular this takes no hypothesis on chronological
comparison across streams, only within each stream. -/
theorem chen_integerResidual_iff_two_pivot_marks
    {α G Z : Type*} [Fintype α] [LinearOrder α] [Fintype G] [Fintype Z] {n : ℕ}
    (M : Matroid α) (hE : M.E = univ) (F : ℤ → Set α) (hF : Monotone F)
    (a : ℤ) (hFe : ∀ k < a, F k = M.closure ∅) (ε : Fin 2)
    (K : ParityWindow a ε → Set α) (hK : ∀ b, K b ⊆ F b.val.val)
    (g : G → α) (ν : G → ℤ) (hν : ∀ i, a ≤ ν i ∧ ν i ≤ 0)
    (z : Z → α) (β : Z → ParityWindow a ε)
    (hz : ∀ w, z w ∈ generatedPath M F g ν (β w).val.val) (test : Fin n → α)
    (i : Fin n) :
    let old₁ := fun k : IntWindow a => F k.val
    let old₂ := phaseOld (fun b : ParityWindow a ε => F b.val.val) K
    let stage₁ := blockStage old₁ (windowPlacement a ν hν)
    let stage₂ := blockStage old₂ (phasePlacement (parityPlacement a ε ν hν) β)
    ∀ (time₁ : BlockOld old₁ ⊕ G → ℕ) (time₂ : BlockOld old₂ ⊕ (G ⊕ Z) → ℕ),
      (∀ p q, stage₁ p < stage₁ q → time₁ p < time₁ q) →
      (∀ p q, stage₂ p < stage₂ q → time₂ p < time₂ q) →
      ∀ p q, IsPivot M (blockLabel old₁ g) time₁ (test i) p →
        IsPivot M (blockLabel old₂ (Sum.elim g z)) time₂ (test i) q →
        (i ∈ integerResidual M (generatedPath M F g ν) test a ε K z β ↔
          validBirthMark a ε (stage₁ p) = true ∧ (ofLex (stage₂ q)).2 = true) := by
  dsimp only
  intro t₁ t₂ ht₁ ht₂ p q hp hq
  rw [← chen_integerResidual_eq_two_birth_patterns M hE F hF a hFe ε K hK g ν hν z β hz test]
  exact Finset.mem_inter.trans (and_congr
    (chen_pivot_mark_of_stage_order M _ g _ test _ t₁ ht₁ i p hp).symm
    (chen_pivot_mark_of_stage_order M _ (Sum.elim g z) _ test _ t₂ ht₂ i q hq).symm)

end TightCorner


