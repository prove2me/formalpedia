-- Prove2me | solution 3 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.mat_blkL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:13:34.079009+00:00
-- url     : https://prove2.me/submissions/b659beac-1a17-4a13-ba23-493d6fa45d99

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
theorem solution (d n : ℕ) (h : HS L n) (w : InfinitePlace L) :
    mat (blkL d n h) w = Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ mat h w) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold mat; first | rfl | omega | ring | norm_num | simp_all | grind)
