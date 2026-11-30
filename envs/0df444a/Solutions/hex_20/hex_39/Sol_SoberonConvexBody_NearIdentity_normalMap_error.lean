-- Prove2me | solution 1 for SoberonConvexBody.NearIdentity.normalMap_error
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:40:36.748387+00:00
-- url     : https://prove2.me/submissions/ef7d1a41-d1cb-468a-9c08-5d9b514b846f

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
set_option maxHeartbeats 1000000 in
theorem _root_.solution {q : Fin 4 -> E4} (hq : IsONFrame q)
    (n : Fin 4 -> E4) (d : Real) (hd : 0 ≤ d)
    (h : forall i, norm (n i-q i) ≤ d) (x : E4) :
    norm (normalMap hq n x-x) ≤ 4*d*norm x  := by
  have heq : ∀ i, hq.toIsometry (EuclideanSpace.single i 1) = q i := by
    intro i
    unfold SoberonConvexBody.Tensors.IsONFrame.toIsometry
    rw [OrthonormalBasis.repr_symm_single]
    simp [SoberonConvexBody.Tensors.IsONFrame.toONBasis, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hco : ∀ i, x i = inner ℝ (hq.toIsometry x) (q i) := by
    intro i
    rw [← heq i, hq.toIsometry.inner_map_map]
    simp [EuclideanSpace.inner_single_right]
  have key : ∀ i, |(SoberonConvexBody.NearIdentity.normalMap hq n x - x) i| ≤ norm x * d := by
    intro i
    have e : (SoberonConvexBody.NearIdentity.normalMap hq n x - x) i = inner ℝ (hq.toIsometry x) (n i - q i) := by
      rw [PiLp.sub_apply, SoberonConvexBody.NearIdentity.normalMap_apply, inner_sub_right, ← hco i]
    rw [e]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hq.toIsometry.norm_map]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
  have hsq : norm (SoberonConvexBody.NearIdentity.normalMap hq n x - x)^2 ≤ (4*d*norm x)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have : ∀ i : Fin 4, ((SoberonConvexBody.NearIdentity.normalMap hq n x - x) i)^2 ≤ (norm x * d)^2 := by
      intro i
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (key i) 2
    refine (Finset.sum_le_sum (fun i _ => this i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (4*d*norm x)^2 = 16*(norm x*d)^2 by ring]
    push_cast
    linarith [sq_nonneg (norm x * d)]
  have h0 : 0 ≤ 4*d*norm x := by
    have := norm_nonneg x; positivity
  exact (sq_le_sq₀ (norm_nonneg _) h0).1 hsq

