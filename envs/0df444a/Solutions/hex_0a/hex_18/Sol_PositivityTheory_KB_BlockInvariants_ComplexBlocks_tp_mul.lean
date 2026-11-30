-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.tp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:08.850431+00:00
-- url     : https://prove2.me/submissions/40314c52-6cfb-47df-ba3a-97161e6f187f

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
variable {ι : Type} [Fintype ι] {q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (A B : Matrix ι ι ℂ) : tp q (A * B) = tp q A * tp q B := by
  ext I J
  simp only [tp, of_apply, mul_apply]
  rw [Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
