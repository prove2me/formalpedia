-- Prove2me | solution 1 for SheetDecomposition.IsPt.join_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:11:13.216285+00:00
-- url     : https://prove2.me/submissions/887590ca-1278-44d8-803f-bad9107a11b1

import Definitions.hex_e4.hex_36.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushVal
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_56.hex_23.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushNumEq
import Theorems.hex_20.hex_91.Thm_SheetDecomposition_fnField_le_join_inl
import Theorems.hex_81.hex_e1.Thm_SheetDecomposition_finite_of_le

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)]
namespace SheetDecomposition
namespace IsPt
theorem _root_.solution {y : (Σ b, ι b) → Ω} {y' : (Σ b, ι' b) → Ω} {d : ℕ} (h : IsPt k y d) (h' : ∀ b, ∃ i, y' ⟨b, i⟩ ≠ 0) :
    IsPt k (joinPt y y') d := by
  obtain ⟨h0, hf, ht⟩ := h
  refine ⟨?_, ?_, ht⟩
  · rintro (b | b)
    · exact h0 b
    · exact h' b
  · haveI := hf
    exact finite_of_le (fnField_le_join_inl (k := k) y y')
end IsPt
end SheetDecomposition
