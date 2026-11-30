-- Prove2me | solution 1 for GlobalTheory.T.permutation_block_counts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:09:46.977223+00:00
-- url     : https://prove2.me/submissions/1b1ef36d-99ec-4fc7-9bc6-2be9c48ebdfc

import Mathlib
import Definitions.hex_9b.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermutationBlockCounts
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_9e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermutationBlockCountsStatement
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_CompanionTheory_CellSizes_sizes_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {α : Type} [Fintype α] [LinearOrder α] {N : ℕ} {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {β' : Type} [Fintype β'] [LinearOrder β'] {m' : β' → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)] (e : (Σ i, m i) ≃ Fin N) (e' : (Σ j, m' j) ≃ Fin N) (w : Equiv.Perm (Fin N)), (∀ i, ∑ j, ((Finset.univ.filter fun x : Fin N => blk e x = i ∧ blk e' (w.symm x) = j).card) = Fintype.card (m i)) ∧ ∀ j, ∑ i, ((Finset.univ.filter fun x : Fin N => blk e x = i ∧ blk e' (w.symm x) = j).card) = Fintype.card (m' j) := by
  first | exact @GlobalTheory.CompanionTheory.CellSizes.sizes_sum | exact GlobalTheory.CompanionTheory.CellSizes.sizes_sum | (intros; apply GlobalTheory.CompanionTheory.CellSizes.sizes_sum <;> assumption)
end _root_.GlobalTheory.T
