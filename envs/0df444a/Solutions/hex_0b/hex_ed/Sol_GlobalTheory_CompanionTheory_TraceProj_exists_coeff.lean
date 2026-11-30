-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceProj.exists_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:49:14.471821+00:00
-- url     : https://prove2.me/submissions/fb2c86e5-501b-48a3-91db-c12c686b872c

import Mathlib
import Definitions.hex_de.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorFieldEmbedding
import Theorems.hex_78.hex_99.Thm_GlobalTheory_CompanionTheory_TraceProj_injective_of_charZero
import Theorems.hex_3a.hex_f0.Thm_GlobalTheory_CompanionTheory_TraceProj_sum_repr_smul_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceProj
namespace GlobalTheory.CompanionTheory.TraceProj
theorem _root_.solution (E : Type) [Field E] [NumberField E] (K : Type) [Field K] [CharZero K]
    (σ : 𝓞 E →+* K) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (𝓞 E)) (B : Basis ι ℚ E)
    (hB : ∀ i, B i = algebraMap (𝓞 E) E (b i)) :
    ∃ c : ι → K, ∑ k, c k * σ (b k) = 1 ∧
      ∀ (a : 𝓞 E) (l : ι), ∑ k, ((b.repr (a * b k) l : ℤ) : K) * c k = σ a * c l := by
  have hnd := traceForm_nondegenerate ℚ E
  let D := (Algebra.traceForm ℚ E).dualBasis hnd B
  have hD : ∀ i j, Algebra.traceForm ℚ E (D j) (B i) = if i = j then 1 else 0 := fun i j =>
    LinearMap.BilinForm.apply_dualBasis_left hnd B j i
  have hrepr : ∀ (x : E) (k : ι), D.repr x k = Algebra.traceForm ℚ E x (B k) := fun x k =>
    LinearMap.BilinForm.dualBasis_repr_apply hnd B x k
  let σ' : E →+* K := IsFractionRing.lift (injective_of_charZero E K σ)
  have hσ' : ∀ x, σ' (algebraMap (𝓞 E) E x) = σ x := IsFractionRing.lift_algebraMap _
  have h1 : ∑ k, D k * B k = 1 := by
    have h0 : ∑ k, D k * B k - 1 = 0 := by
      refine hnd.1 _ fun x => ?_
      rw [Algebra.traceForm_apply, sub_mul, one_mul, map_sub, sub_eq_zero, Finset.sum_mul, map_sum,
        Algebra.trace_eq_matrix_trace D x, Matrix.trace]
      simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hrepr, Algebra.traceForm_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring_nf
    exact sub_eq_zero.mp h0
  refine ⟨fun k => σ' (D k), ?_, fun a l => ?_⟩
  · calc ∑ k, σ' (D k) * σ (b k) = σ' (∑ k, D k * B k) := by simp [map_sum, hB, hσ']
      _ = 1 := by rw [h1, map_one]
  · have h := congrArg σ' (sum_repr_smul_dual E b B D hB hD hrepr a l)
    simpa [map_sum, map_mul, hσ'] using h
end GlobalTheory.CompanionTheory.TraceProj
