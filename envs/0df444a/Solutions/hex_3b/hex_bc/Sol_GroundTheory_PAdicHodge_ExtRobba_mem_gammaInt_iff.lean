-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.mem_gammaInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:04:54.64339+00:00
-- url     : https://prove2.me/submissions/51988da4-7ee8-4a7c-a5a3-94f6089b23f5

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_46.hex_10.Thm_GroundTheory_PAdicHodge_ExtRobba_tmul_mem_gammaInt
import Theorems.hex_12.hex_12.Thm_GroundTheory_PAdicHodge_ExtRobba_eq_sum_tmul
import Theorems.hex_de.hex_25.Thm_GroundTheory_PAdicHodge_ExtRobba_repr_mem_wittOverInt_of_tmul
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (hι : ∀ a, ‖ι a‖ ≤ 1) {x : Gamma p ι} :
    x ∈ gammaInt p ι ↔ ∀ j, (gammaBasis p ι hϖ).repr x j ∈ wittOverInt p ι := by
  constructor
  · intro hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨w, hw, o, rfl⟩ := hx
      exact repr_mem_wittOverInt_of_tmul p ι hϖ hι hw o
    | zero => simp
    | one =>
      intro j
      rw [Algebra.TensorProduct.one_def]
      exact repr_mem_wittOverInt_of_tmul p ι hϖ hι (one_mem _) 1 j
    | add x y _ _ hx hy =>
      intro j; rw [map_add, Finsupp.add_apply]; exact add_mem (hx j) (hy j)
    | neg x _ hx =>
      intro j; rw [map_neg, Finsupp.neg_apply]; exact neg_mem (hx j)
    | mul x y _ _ hx hy =>
      intro j
      rw [eq_sum_tmul p ι hϖ x, eq_sum_tmul p ι hϖ y, Finset.sum_mul_sum, map_sum,
        Finsupp.finsetSum_apply]
      refine Subring.sum_mem _ fun a _ => ?_
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Subring.sum_mem _ fun b _ => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact repr_mem_wittOverInt_of_tmul p ι hϖ hι (mul_mem (hx a) (hy b)) _ j
  · intro h
    rw [eq_sum_tmul p ι hϖ x]
    exact Subring.sum_mem _ fun j _ => tmul_mem_gammaInt p ι (h j) _
end GroundTheory.PAdicHodge.ExtRobba
