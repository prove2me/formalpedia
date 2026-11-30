-- Prove2me | solution 1 for GlobalTheory.NonarchimedeanSumBound.sum_le_of_nonarch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:22.576124+00:00
-- url     : https://prove2.me/submissions/311c5479-1fe7-432f-80ed-db791b1663cb

import Mathlib
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLeOfNonarch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NonarchimedeanSumBound
namespace GlobalTheory.NonarchimedeanSumBound
theorem _root_.solution {K : Type} [Field K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean (⇑w : K → ℝ)) {ι : Type} (s : Finset ι) (f : ι → K) {c : ℝ}
    (hc : (0 : ℝ) ≤ c) (h : ∀ i ∈ s, (w : K → ℝ) (f i) ≤ c) :
    (w : K → ℝ) (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hw _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
end GlobalTheory.NonarchimedeanSumBound
