-- Prove2me | solution 1 for Bl.general_b_fact.goal1
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T09:25:25.111801+00:00
-- url     : https://prove2.me/submissions/8ceb4d63-17ef-4508-9f36-c201040d56f2

import Mathlib
import Definitions.hex_3b.hex_fa.Def_Lemmata_GeneralBFact_Imports

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open Bl Bl.general_b_fact
namespace Bl.general_b_fact
theorem _root_.solution {R : Type*} [CommRing R] {i N : ℕ} (A : Matrix (Fin i) (Fin N) R)
    (B : Matrix (Fin N) (Fin i) R) :
    (A * B).det = ∑ f : Fin i → Fin N, (∏ a, A a (f a)) * (B.submatrix f id).det := by
  classical
  have h1 : (A * B : Matrix (Fin i) (Fin i) R) = fun a => ∑ k, A a k • B k := by
    funext a j
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h2 : (A * B).det =
      (detRowAlternating : (Fin i → R) [⋀^Fin i]→ₗ[R] R).toMultilinearMap
        (fun a => ∑ k, A a k • B k) := by
    rw [Matrix.det, h1]
    rfl
  rw [h2, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl
end Bl.general_b_fact
