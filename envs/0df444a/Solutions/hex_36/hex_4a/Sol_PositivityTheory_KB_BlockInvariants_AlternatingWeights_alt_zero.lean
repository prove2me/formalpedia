-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.alt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:41:04.96921+00:00
-- url     : https://prove2.me/submissions/8de82d9d-bed9-41f7-9875-acf890c2f2d6

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_09.hex_e0.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_alt_apply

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
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) ℝ) (σ : Equiv.Perm (Fin q))
    (hf : ∀ v, f (v ∘ σ) = f v) (hs : Equiv.Perm.sign σ = -1) :
    ContinuousMultilinearMap.alternatization f = 0 := by
  ext v
  have h1 : ContinuousMultilinearMap.alternatization f v =
      Equiv.Perm.sign σ • ContinuousMultilinearMap.alternatization f v := by
    conv_lhs => rw [alt_apply, ← Equiv.sum_comp (Equiv.mulRight σ)]
    conv_rhs => rw [alt_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have : v ∘ ⇑(π * σ) = (v ∘ π) ∘ σ := by
      ext i; simp [Equiv.Perm.coe_mul]
    simp only [Equiv.coe_mulRight]
    rw [this, hf, Equiv.Perm.sign_mul, mul_comm, mul_smul]
  rw [hs] at h1
  have h2 : ContinuousMultilinearMap.alternatization f v = -ContinuousMultilinearMap.alternatization f v := by
    rw [Units.neg_smul, one_smul] at h1
    exact h1
  have h3 : ContinuousMultilinearMap.alternatization f v = 0 := by linarith
  simpa using h3
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
