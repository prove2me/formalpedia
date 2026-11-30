-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.sym_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:31:21.072266+00:00
-- url     : https://prove2.me/submissions/ff61c9ce-64f0-4474-8802-277bef62e742

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
import Theorems.hex_5b.hex_69.Thm_P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_mul_perm__718d99a21f07
import Theorems.hex_9b.hex_67.Thm_P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__mul_bca0f407e2dc
import Theorems.hex_f6.hex_2d.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_compat_of_comm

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
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
theorem _root_.solution (Z : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ)
    (hZ : ∀ (σ : Equiv.Perm (Fin q)) (w : Fin q → W), Z * perm' σ w = perm' σ w * Z)
    (σ : Equiv.Perm (Fin q)) (I J : Fin q → Ix W m) : Z (I ∘ σ) (J ∘ σ) = Z I J := by
  have := congrFun (congrFun (hZ σ fun i => (I i).1) I) (J ∘ σ)
  rw [mul_perm', perm'_mul] at this
  have hJ : (J ∘ σ) ∘ σ.symm = J := by funext i; simp
  rw [hJ] at this
  rw [if_pos (fun _ => rfl)] at this
  rw [← this]
  by_cases h : Z I J = 0
  · rw [h]; split_ifs <;> rfl
  · rw [if_pos fun i => (compat_of_comm Z hZ I J h i).symm]
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
