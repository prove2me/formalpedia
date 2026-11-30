-- Prove2me | solution 1 for ProportionalTSP.Exact.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:31:16.015053+00:00
-- url     : https://prove2.me/submissions/25cb485b-ee3e-4d1d-8ecf-e109e1c3f9dd

import Definitions.hex_50.hex_63.Def_ProportionalTSP_Exact_Symbolic
section
namespace PTSP.L24
open ProportionalTSP.Exact
theorem sum_price {m k : ℕ} (a : Fin m → ℝ) (A : Assignment m k) :
    ∑ r, a (A r) = ∑ l, (load A l : ℝ) * a l := by
  rw [← Finset.sum_fiberwise Finset.univ A (fun r => a (A r))]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.1 hr).2]), Finset.sum_const,
    nsmul_eq_mul]
  rfl
theorem main {m k : ℕ} (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (A : Assignment m k)
    (hA : TightAssignment w a A) :
    ∀ B : Assignment m k, load B = load A →
      assignmentCost w A ≤ assignmentCost w B ∧
      (assignmentCost w B = assignmentCost w A → TightAssignment w a B) := by
  intro B hB
  have hp : ∑ r, a (A r) = ∑ r, a (B r) := by rw [sum_price, sum_price, hB]
  have hle : ∀ r, w (A r) r + a (A r) ≤ w (B r) r + a (B r) := fun r =>
    (hA r).2 (B r) (Finset.mem_univ _)
  have hsum : ∑ r, (w (B r) r + a (B r) - (w (A r) r + a (A r))) =
      assignmentCost w B - assignmentCost w A := by
    unfold assignmentCost
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hp]; ring
  have hnn : ∀ r ∈ Finset.univ, 0 ≤ w (B r) r + a (B r) - (w (A r) r + a (A r)) :=
    fun r _ => by linarith [hle r]
  refine ⟨?_, fun heq => ?_⟩
  · have := Finset.sum_nonneg hnn; linarith
  · have h0 : ∑ r, (w (B r) r + a (B r) - (w (A r) r + a (A r))) = 0 := by rw [hsum, heq]; ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0
    intro r
    refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
    have := hz r (Finset.mem_univ _)
    have := (hA r).2 j hj
    linarith
end PTSP.L24

end
open ProportionalTSP.Exact
open scoped Classical
theorem solution {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (A : Assignment m k)
    (hA : TightAssignment w a A) :
    ∀ B : Assignment m k, load B = load A →
      assignmentCost w A ≤ assignmentCost w B ∧
      (assignmentCost w B = assignmentCost w A → TightAssignment w a B) :=
  PTSP.L24.main w a A hA

