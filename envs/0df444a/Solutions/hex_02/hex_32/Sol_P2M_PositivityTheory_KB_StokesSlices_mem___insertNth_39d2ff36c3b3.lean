-- Prove2me | solution 1 for P2M_PositivityTheory_KB_StokesSlices_mem___insertNth_39d2ff36c3b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:16:00.073365+00:00
-- url     : https://prove2.me/submissions/e963c4b9-8b73-44fc-aa28-aaa29b6a3ae3

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
import Theorems.hex_72.hex_aa.Thm_P2M_PositivityTheory_KB_StokesSlices_sum_insertNth__846859507bd4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
namespace PositivityTheory.KB.StokesSlices
theorem _root_.solution {m : ℕ} (i : Fin (m + 1)) (x : ℝ) (s : Fin m → ℝ) :
    i.insertNth x s ∈ Δ (m + 1) ↔ s ∈ Δ m ∧ x ∈ Icc 0 (1 - ∑ j, s j) := by
  simp only [Δ, mem_ofPred_eq, mem_Icc, sum_insertNth', i.forall_iff_succAbove,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨hx, hs⟩, h⟩
    exact ⟨⟨hs, by
      have : 0 ≤ ∑ j, s j := Finset.sum_nonneg fun j _ => hs j
      linarith⟩, hx, by linarith⟩
  · rintro ⟨⟨hs, _⟩, hx, h⟩
    exact ⟨⟨hx, hs⟩, by linarith⟩
end PositivityTheory.KB.StokesSlices
