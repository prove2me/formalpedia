-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.eval_polyOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:16:00.952519+00:00
-- url     : https://prove2.me/submissions/8da17063-bd4d-4e26-a4fc-7db0e0cd6a98

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
import Theorems.hex_fb.hex_0a.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_tp_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}
open MvPolynomial
namespace PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
theorem _root_.solution {K : Type} [Fintype K] [DecidableEq K]
    (φ : Matrix (Fin q → ι) (Fin q → ι) ℂ →ₗ[ℂ] ℂ) (M : K → Matrix ι ι ℂ) (c : K → ℂ) :
    eval c (polyOf φ M) = φ (tp q (∑ k, c k • M k)) := by
  rw [tp_sum, map_sum, polyOf, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, eval_C, map_prod]
  simp only [eval_X]
  ring
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
