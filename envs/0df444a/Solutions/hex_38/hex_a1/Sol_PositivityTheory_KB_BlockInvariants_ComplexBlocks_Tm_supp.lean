-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.Tm_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:31:16.565986+00:00
-- url     : https://prove2.me/submissions/b2cd54f4-a3f9-4a0d-96ca-39d34341cff3

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open Classical
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants PositivityTheory.KB.BlockInvariants.ComplexBlocks
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => HS L N) ℝ) (I J : Fin q → Ix (InfinitePlace L) N)
    (h : Tm f I J ≠ 0) (i : Fin q) : (I i).1 = (J i).1 := by
  by_contra hc
  apply h
  refine Finset.sum_eq_zero fun κ _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
  have h1 : ¬(I i = ((κ i).1, (κ i).2.1) ∧ J i = ((κ i).1, (κ i).2.2.1)) := by
    rintro ⟨h1, h2⟩; exact hc (by rw [h1, h2])
  have h2 : ¬(I i = ((κ i).1, (κ i).2.2.1) ∧ J i = ((κ i).1, (κ i).2.1)) := by
    rintro ⟨h1, h2⟩; exact hc (by rw [h1, h2])
  simp only [gc, if_neg h1, if_neg h2, add_zero]
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
