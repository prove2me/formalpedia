-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.conj_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:31.708126+00:00
-- url     : https://prove2.me/submissions/a8aead45-eb8b-4bd8-a707-0064130c7b84

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_72.hex_76.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_tp_blk_supp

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
theorem _root_.solution (d1 d2 : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ)
    (A : Matrix (Fin q → Ix (InfinitePlace L) N) (Fin q → Ix (InfinitePlace L) N) ℂ)
    (hA : ∀ I J, A I J ≠ 0 → ∀ i, (I i).1 = (J i).1) (X Y : Fin q → Ix (InfinitePlace L) N)
    (h : (tp q (blk d1) * A * tp q (blk d2)) X Y ≠ 0) (i : Fin q) : (X i).1 = (Y i).1 := by
  rw [mul_apply] at h
  obtain ⟨J, -, hJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hJ
  rw [mul_apply] at h1
  obtain ⟨I, -, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 hI
  rw [tp_blk_supp d1 X I h3 i, hA I J h4 i, tp_blk_supp d2 J Y h2 i]
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
