-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:49:54.972342+00:00
-- url     : https://prove2.me/submissions/afcd0ee9-fd9c-4382-b125-ba8ad71a2f47

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_8f.hex_41.Thm_P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__E_5cbe07a95ba7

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
theorem _root_.solution (A A' : Matrix (Fin q → Ix (InfinitePlace L) N) (Fin q → Ix (InfinitePlace L) N) ℂ)
    (hA : ∀ I J, A I J ≠ 0 → ∀ i, (I i).1 = (J i).1) (hA' : ∀ I J, A' I J ≠ 0 → ∀ i, (I i).1 = (J i).1)
    (h : ∀ Z : Fin q → InfinitePlace L → Matrix (Fin N) (Fin N) ℂ,
      fT' A (fun i => blk (Z i)) = fT' A' (fun i => blk (Z i))) : A = A' := by
  ext I J
  by_cases hc : ∀ i, (I i).1 = (J i).1
  · have := h fun i w => if w = (I i).1 then
      Matrix.of (fun a b => if a = (I i).2 ∧ b = (J i).2 then (1 : ℂ) else 0) else 0
    rwa [fT'_E A I J hc, fT'_E A' I J hc] at this
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    have h1 : A I J = 0 := by by_contra h1; exact hi (hA I J h1 i)
    have h2 : A' I J = 0 := by by_contra h2; exact hi (hA' I J h2 i)
    rw [h1, h2]
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
