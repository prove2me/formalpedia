-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.blk_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:30.872152+00:00
-- url     : https://prove2.me/submissions/4938494b-66ec-42b7-ab7c-e243d507ba36

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_12.hex_08.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_blk_transpose
import Theorems.hex_ee.hex_ed.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_blk_map_star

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
variable {W : Type} [Fintype W] {m : ℕ}
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (d : W → Matrix (Fin m) (Fin m) ℂ) : (blk d)ᴴ = blk fun w => (d w)ᴴ := by
  rw [conjTranspose, blk_transpose, blk_map_star]
  rfl
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
