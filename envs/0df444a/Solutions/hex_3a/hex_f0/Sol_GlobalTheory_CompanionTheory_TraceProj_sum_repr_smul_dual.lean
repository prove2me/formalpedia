-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceProj.sum_repr_smul_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:40:08.592841+00:00
-- url     : https://prove2.me/submissions/a09ce946-35e1-4e45-aec6-cd1d7a2b242d

import Mathlib
import Definitions.hex_de.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorFieldEmbedding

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
theorem _root_.solution (E : Type) [Field E] [NumberField E] {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ (𝓞 E)) (B D : Basis ι ℚ E)
    (hB : ∀ i, B i = algebraMap (𝓞 E) E (b i))
    (hD : ∀ i j, Algebra.traceForm ℚ E (D j) (B i) = if i = j then 1 else 0)
    (hrepr : ∀ (x : E) (k : ι), D.repr x k = Algebra.traceForm ℚ E x (B k))
    (a : 𝓞 E) (l : ι) :
    ∑ k, ((b.repr (a * b k) l : ℤ) : E) * D k = algebraMap (𝓞 E) E a * D l := by
  have hB' : ∀ k, algebraMap (𝓞 E) E a * B k = ∑ i, ((b.repr (a * b k) i : ℤ) : E) * B i := by
    intro k
    rw [hB k, ← map_mul]
    conv_lhs => rw [← b.sum_repr (a * b k)]
    simp [map_sum, hB, zsmul_eq_mul]
  have hterm : ∀ k i, Algebra.trace ℚ E (D l * (((b.repr (a * b k) i : ℤ) : E) * B i)) =
      (b.repr (a * b k) i : ℚ) * (if i = l then 1 else 0) := by
    intro k i
    rw [← hD i l, Algebra.traceForm_apply, mul_left_comm,
      show (((b.repr (a * b k) i : ℤ) : E)) * (D l * B i) =
        (b.repr (a * b k) i : ℚ) • (D l * B i) by rw [Rat.smul_def]; push_cast; rfl,
      LinearMap.map_smul, smul_eq_mul]
  have hcoord : ∀ k, D.repr (algebraMap (𝓞 E) E a * D l) k = (b.repr (a * b k) l : ℚ) := by
    intro k
    rw [hrepr, Algebra.traceForm_apply, mul_comm (algebraMap (𝓞 E) E a) (D l), mul_assoc, hB' k,
      Finset.mul_sum, map_sum]
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc ∑ k, ((b.repr (a * b k) l : ℤ) : E) * D k
      = ∑ k, D.repr (algebraMap (𝓞 E) E a * D l) k • D k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hcoord, Rat.smul_def]
        push_cast
        rfl
    _ = algebraMap (𝓞 E) E a * D l := D.sum_repr _
end GlobalTheory.CompanionTheory.TraceProj
