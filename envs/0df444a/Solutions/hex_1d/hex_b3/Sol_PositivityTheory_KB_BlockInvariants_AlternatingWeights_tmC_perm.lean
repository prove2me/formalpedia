-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:25.2276+00:00
-- url     : https://prove2.me/submissions/ea1dcbad-9580-47d2-b4ed-e9fc97b0cd4a

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_c8.hex_2f.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_pos
import Theorems.hex_ca.hex_40.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_neg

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
namespace PositivityTheory.KB.BlockInvariants.AlternatingWeights
theorem _root_.solution {N q : ℕ} (σ : Equiv.Perm (Fin q)) (w : Fin q → InfinitePlace L) (Y : Fin q → HS L N) :
    tmC σ w (Y ∘ σ) = tmC σ w Y := by
  by_cases hw : ∀ i, w (σ i) = w i
  · rw [tmC_pos hw, tmC_pos hw]
    have h1 : ∀ a : Fin q → Fin N, ∏ i, mat ((Y ∘ σ) i) (w i) (a i) (a (σ i)) =
        ∏ j, mat (Y j) (w j) (a (σ⁻¹ j)) (a j) := by
      intro a
      rw [← Equiv.prod_comp σ (fun j => mat (Y j) (w j) (a (σ⁻¹ j)) (a j))]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [hw i]
    simp only [h1]
    rw [← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin N)))]
    refine Finset.sum_congr rfl fun b _ => Finset.prod_congr rfl fun j _ => ?_
    simp
  · rw [tmC_neg hw, tmC_neg hw]
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
