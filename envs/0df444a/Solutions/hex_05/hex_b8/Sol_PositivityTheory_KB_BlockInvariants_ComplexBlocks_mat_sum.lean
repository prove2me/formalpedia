-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.mat_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:27:46.882933+00:00
-- url     : https://prove2.me/submissions/0742c270-a1f1-474e-b702-9dced50c66ea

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
theorem _root_.solution {ι : Type} (s : Finset ι) (f : ι → HS L N) (w : InfinitePlace L) :
    mat (∑ i ∈ s, f i) w = ∑ i ∈ s, mat (f i) w := by
  ext a b
  simp [mat, Submodule.coe_sum, Finset.sum_apply, Matrix.sum_apply]
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
