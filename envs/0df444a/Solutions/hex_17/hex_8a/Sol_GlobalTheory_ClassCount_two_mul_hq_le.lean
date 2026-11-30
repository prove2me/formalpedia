-- Prove2me | solution 1 for GlobalTheory.ClassCount.two_mul_hq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:16:55.60605+00:00
-- url     : https://prove2.me/submissions/fba73a95-b925-41b2-bcfa-836a8f1084df

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_a8.hex_39.Thm_GlobalTheory_ClassCount_hq_conjugate
import Theorems.hex_5f.hex_d0.Thm_GlobalTheory_ClassCount_sum_hq_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}
namespace GlobalTheory.ClassCount
theorem _root_.solution {S : HermForm K r} (M : Majorant S) (σ : K →+* ℂ) (x : Fin r → K) :
    2 * hq (M.H σ) (embVec σ x) ≤ ∑ τ : K →+* ℂ, hq (M.H τ) (embVec τ x) := by
  rw [sum_hq_eq]
  have h : hq (M.H σ) (embVec σ x) = hq (M.H (InfinitePlace.mk σ).embedding)
      (embVec (InfinitePlace.mk σ).embedding x) := by
    rcases InfinitePlace.embedding_mk_eq σ with h1 | h1
    · rw [h1]
    · rw [h1, hq_conjugate]
  rw [h]
  refine mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun w : InfinitePlace K => hq (M.H w.embedding) (embVec w.embedding x))
    (fun w _ => ?_) (Finset.mem_univ _)) zero_le_two
  exact (Complex.nonneg_iff.1 ((M.posDef _).posSemidef.dotProduct_mulVec_nonneg _)).1
end GlobalTheory.ClassCount
