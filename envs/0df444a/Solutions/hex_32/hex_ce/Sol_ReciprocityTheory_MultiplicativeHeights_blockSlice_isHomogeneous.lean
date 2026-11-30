-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.blockSlice_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T15:17:08.177007+00:00
-- url     : https://prove2.me/submissions/6561389e-c003-44b3-b971-23c6112f32b9

import Definitions.hex_92.hex_15.Def_ReciprocityTheory_SemistableReduction_IntCoresB
import Definitions.hex_50.hex_f4.Def_ReciprocityTheory_SemistableReduction_IntCores

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory MvPolynomial
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution {B n : ℕ} {a : Fin B → ℕ} {f : MvPolynomial (Fin B × Fin n) ℂ}
    (hf : IsMultiHomogeneous a f) (b : Fin B) (p : Fin B → Fin n → ℂ) :
    (bind₁ (blockSlice b p) f).IsHomogeneous (a b) := by
  rw [f.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro s hs
  rw [bind₁_monomial]
  have hdeg : ∀ q, (blockSlice b p q).IsHomogeneous (if q.1 = b then 1 else 0) := by
    intro q; unfold blockSlice; split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_C _ _
  have hprod := IsHomogeneous.prod s.support (fun q => blockSlice b p q ^ s q)
    (fun q => (if q.1 = b then 1 else 0) * s q) (fun q _ => (hdeg q).pow (s q))
  have hsum : ∑ q ∈ s.support, (if q.1 = b then 1 else 0) * s q = a b := by
    rw [Finset.sum_subset (Finset.subset_univ _)
      (fun q _ hq => by simp [Finsupp.notMem_support_iff.1 hq])]
    rw [← hf s hs b, Fintype.sum_prod_type]
    simp [ite_mul]
  rw [← zero_add (a b), ← hsum]
  exact (isHomogeneous_C _ _).mul hprod
end ReciprocityTheory.MultiplicativeHeights
