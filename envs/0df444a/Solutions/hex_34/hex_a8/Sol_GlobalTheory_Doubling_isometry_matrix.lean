-- Prove2me | solution 1 for GlobalTheory.Doubling.isometry_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:56:28.585861+00:00
-- url     : https://prove2.me/submissions/acce5e95-3ecf-4163-8b2d-f93b8eeeab1a

import Mathlib
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
namespace GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}
private theorem conj_single_lemma (c : E ≃+* E) (i : Fin r) :
    (fun k => c ((Pi.single i (1 : E) : Fin r → E) k)) = (Pi.single i (1 : E) : Fin r → E) := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]
end GlobalTheory.Doubling
end

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}
namespace GlobalTheory.Doubling
theorem _root_.solution (c : E ≃+* E) (J g : Matrix (Fin r) (Fin r) E)
    (h : ∀ x x' : Fin r → E, (fun i => c (x i)) ⬝ᵥ J.mulVec x' =
      (fun i => c ((g.mulVec x) i)) ⬝ᵥ J.mulVec (g.mulVec x')) :
    (g.map c).transpose * J * g = J := by
  ext i j
  have h1 := h (Pi.single i 1) (Pi.single j 1)
  rw [conj_single_lemma c i] at h1
  simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] at h1
  rw [h1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, dotProduct,
    Matrix.mulVec, Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring)
end GlobalTheory.Doubling
