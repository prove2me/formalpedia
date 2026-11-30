-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.shape_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:31:42.197597+00:00
-- url     : https://prove2.me/submissions/9daf4452-bd56-4fc8-85b6-8e46c6bcb1d5

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
import Theorems.hex_5f.hex_94.Thm_PositivityTheory_HtPt_Flagb_map_smul_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {o Ω L : Type} [CommRing o] [Field Ω] [Algebra o Ω] {A : Subalgebra o Ω} [AddCommGroup L] [Module Ω L]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution {r : ℕ} (b₀ : Fin r → L) (e : Fin r → Ω) (he : ∀ a, e a ≠ 0)
    (N : Submodule A (Module.Dual Ω L)) (c : Fin r → Ω) (hc : ∀ a, c a ≠ 0) (n : Module.Basis (Fin r) A N)
    (hn : ∀ i, (∀ j < i, (n i).1 (b₀ j) = 0) ∧ (n i).1 (b₀ i) = (c i * e i)⁻¹) :
    ∃ bW : Module.Basis (Fin r) A (Module.Dual A N), ∀ a, ∃ cf : Fin r → Ω, (∀ a', a < a' → cf a' = 0) ∧
      cf a = c a ∧ ∀ z : N, algebraMap A Ω (bW a z) = ∑ a', cf a' * Module.Dual.eval Ω L (e a' • b₀ a') z.1 := by
  classical
  let U : Matrix (Fin r) (Fin r) Ω := fun i j => (n i).1 (b₀ j)
  have hU : U.BlockTriangular id := fun i j h => (hn i).1 j h
  have hdet : U.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      show (n i).1 (b₀ i) ≠ 0
      rw [(hn i).2]; exact inv_ne_zero (mul_ne_zero (hc i) (he i))
  letI := U.invertibleOfIsUnitDet (IsUnit.mk0 _ hdet)
  have hU' : U⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hU
  have hmul : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U (IsUnit.mk0 _ hdet)
  refine ⟨n.dualBasis, fun a => ⟨fun a' => U⁻¹ a' a / e a', fun a' h => ?_, ?_, fun z => ?_⟩⟩
  · show _ / _ = _
    rw [hU' (show id a < id a' from h), zero_div]
  · have := congrFun (congrFun hmul a) a
    rw [Matrix.mul_apply, Finset.sum_eq_single a, Matrix.one_apply_eq] at this
    · have h2 : U a a = (c a * e a)⁻¹ := (hn a).2
      rw [h2] at this
      have h3 := hc a
      have h4 := he a
      show _ / _ = _
      field_simp at this ⊢
      linear_combination this
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hU (show id k < id a from h), zero_mul]
      · rw [hU' (show id a < id k from h), mul_zero]
    · simp
  · have hz : (z : Module.Dual Ω L) = ∑ i, n.repr z i • (n i).1 := by
      have := congrArg N.subtype (n.sum_repr z)
      rw [map_sum] at this
      exact this.symm
    rw [Module.Basis.dualBasis_apply, hz]
    simp only [map_sum, Finset.mul_sum]
    simp only [fun a' i => map_smul_alg (Module.Dual.eval Ω L (e a' • b₀ a')) (n.repr z i) (n i).1]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ a', U⁻¹ a' a / e a' * (algebraMap A Ω (n.repr z i) * Module.Dual.eval Ω L (e a' • b₀ a') (n i).1) =
        algebraMap A Ω (n.repr z i) * (U * U⁻¹) i a := by
      intro i
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      have := he a'
      rw [Module.Dual.eval_apply, map_smul, smul_eq_mul]
      change _ = _ * ((n i).1 (b₀ a') * _)
      field_simp
    rw [Finset.sum_congr rfl fun i _ => this i, hmul]
    simp [Matrix.one_apply]
end PositivityTheory.HtPt.Flagb
