-- Prove2me | solution 1 for GlobalTheory.gramTri_form_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:13:46.501859+00:00
-- url     : https://prove2.me/submissions/30c5f3ea-3a99-4cb4-83c9-a9b60732dbe8

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_82.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangular
import Theorems.hex_23.hex_b5.Thm_GlobalTheory_gramTri_form_sum_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped Matrix
open GlobalTheory
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory
theorem _root_.solution (h : HermFam K V) (σ : K →+* ℂ) (z : V) {ι : Type} (s : Finset ι)
    (f : ι → V) : h.form σ (∑ k ∈ s, f k) z = ∑ k ∈ s, h.form σ (f k) z := by
  rw [← h.conj_symm σ z, gramTri_form_sum_right, map_sum]
  simp only [h.conj_symm]
end GlobalTheory
