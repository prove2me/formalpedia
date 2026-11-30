-- Prove2me | solution 1 for UpperTheory.GalS.Dbl.hankel_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:18:43.561517+00:00
-- url     : https://prove2.me/submissions/54e957b7-848a-47a8-9a62-b0d67d73bbfc

import Mathlib
import Definitions.hex_2f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SpanMulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Dbl
open Polynomial Matrix
namespace UpperTheory.GalS.Dbl
theorem _root_.solution {K : Type} [Field K] {n d u : ℕ} (h : d + u < n) (A : Matrix (Fin d) (Fin d) K)
    (B : Matrix (Fin u) (Fin u) K) :
    (Matrix.of fun i j : Fin n => 2 * (A ^ ((i : ℕ) + j)).trace + (B ^ ((i : ℕ) + j)).trace).det = 0 := by
  have hm : (A.charpoly * B.charpoly).Monic := A.charpoly_monic.mul B.charpoly_monic
  have hdeg : (A.charpoly * B.charpoly).natDegree = d + u := by
    rw [A.charpoly_monic.natDegree_mul B.charpoly_monic]; simp
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => (A.charpoly * B.charpoly).coeff j, fun e => ?_, ?_⟩
  · have := congrFun e ⟨d + u, h⟩
    simp only [Pi.zero_apply] at this
    rw [← hdeg, hm.coeff_natDegree] at this
    exact one_ne_zero this
  · funext i
    have key : ∀ {m : ℕ} (C : Matrix (Fin m) (Fin m) K), aeval C (A.charpoly * B.charpoly) = 0 →
        ∑ j : Fin n, (C ^ ((i : ℕ) + j)).trace * (A.charpoly * B.charpoly).coeff j = 0 := fun C hC => by
      rw [aeval_eq_sum_range' (n := n) (by omega), Finset.sum_range] at hC
      have := congrArg (fun Z => (C ^ (i : ℕ) * Z).trace) hC
      simp only [Finset.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, mul_zero, trace_zero, ← pow_add] at this
      simpa [mul_comm] using this
    have hA := key A (by rw [map_mul, Matrix.aeval_self_charpoly, zero_mul])
    have hB := key B (by rw [map_mul, Matrix.aeval_self_charpoly, mul_zero])
    simp only [mulVec, dotProduct, of_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hA, hB, Pi.zero_apply]
    simp
end UpperTheory.GalS.Dbl
