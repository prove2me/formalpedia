-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.sd2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:27:50.079733+00:00
-- url     : https://prove2.me/submissions/4d37a98e-42b0-4c59-8699-7d4b5de53ba4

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
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (f : Fin N → Fin N → ℂ) (i j : Fin N) :
    ∑ a, ∑ b, (if i = b ∧ j = a then f a b else 0) = f j i := by
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro b _ hb; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hb]
  · simp
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
