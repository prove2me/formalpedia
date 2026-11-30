-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__Tm_c0b5a9626047
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:44:03.161448+00:00
-- url     : https://prove2.me/submissions/02bfa0fe-4eab-4dc6-9c71-4b3038319c2e

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_c2.hex_cd.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_prod_sum_sum
import Theorems.hex_dc.hex_56.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_sum3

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
theorem _root_.solution (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => HS L N) ℝ)
    (B : Fin q → Matrix (Ix (InfinitePlace L) N) (Ix (InfinitePlace L) N) ℂ) :
    fT' (Tm f) B = ∑ κ : Fin q → K L N, (∏ i, lc (κ i) (B i)) * (f (fun i => MH (κ i)) : ℂ) := by
  unfold fT' Tm lc
  simp only [prod_sum_sum, Finset.sum_mul]
  rw [sum3]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib]
  ring
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
