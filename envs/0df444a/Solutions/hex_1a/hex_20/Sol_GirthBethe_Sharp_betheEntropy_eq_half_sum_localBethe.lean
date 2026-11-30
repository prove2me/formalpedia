-- Prove2me | solution 1 for GirthBethe.Sharp.betheEntropy_eq_half_sum_localBethe
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:22:18.382136+00:00
-- url     : https://prove2.me/submissions/b6a4a543-f05a-40db-b23c-ce37b510d577

import Mathlib
import Definitions.hex_e3.hex_c5.Def_GirthBethe_Sharp_BipartiteGraph
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals

open Finset GirthBethe.Sharp

namespace GBx_EQ21
open scoped Classical


variable {L R : Type*} [Fintype L] [Fintype R]

lemma localBethe_eq {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    localBethe q = ∑ i, (Real.negMulLog (q i) + (1 - q i) * Real.log (1 - q i)) := by
  unfold localBethe shannon compEntropy FuchsThesis.Types.entropy
  rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring

lemma sum_vertex_edge (E : Finset (L × R)) (f : Edge E → ℝ) :
    ∑ v : L ⊕ R, ∑ e : IncEdge E v, f e.1 = 2 * ∑ e : Edge E, f e := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ u : L, ∑ e : IncEdge E (Sum.inl u), f e.1 = ∑ e, f e := by
    rw [← Finset.sum_fiberwise univ (fun e : Edge E => e.1.1) f]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_subtype (univ.filter fun e : Edge E => e.1.1 = u)
      (by intro x; simp [Inc]) f).symm
  have h2 : ∑ w : R, ∑ e : IncEdge E (Sum.inr w), f e.1 = ∑ e, f e := by
    rw [← Finset.sum_fiberwise univ (fun e : Edge E => e.1.2) f]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_subtype (univ.filter fun e : Edge E => e.1.2 = u)
      (by intro x; simp [Inc]) f).symm
  rw [h1, h2]; ring

lemma betheEntropy_eq (E : Finset (L × R)) (p : Edge E → ℝ) :
    betheEntropy E p = (1 / 2) * ∑ v, localBethe (localVec p v) := by
  simp only [localBethe_eq, localVec]
  rw [sum_vertex_edge E (fun e => Real.negMulLog (p e) + (1 - p e) * Real.log (1 - p e))]
  unfold betheEntropy
  rw [← mul_assoc]; norm_num
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Real.negMulLog]

end GBx_EQ21

theorem solution {L R : Type*} [Fintype L] [Fintype R]
    (E : Finset (L × R)) (p : Edge E → ℝ) :
    betheEntropy E p = (1 / 2 : ℝ) * ∑ v : L ⊕ R, localBethe (localVec p v) :=
  GBx_EQ21.betheEntropy_eq E p
