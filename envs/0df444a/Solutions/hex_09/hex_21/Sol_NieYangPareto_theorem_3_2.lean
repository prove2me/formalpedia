-- Prove2me | solution 1 for NieYangPareto.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T17:28:19.955461+00:00
-- url     : https://prove2.me/submissions/65fbee4e-8cfa-4fa5-b456-759015ed36a7

import Mathlib
import Definitions.hex_7c.hex_48.Def_NieYangPareto_MOP
import Definitions.hex_6d.hex_24.Def_NieYangPareto_ParetoNotions
import Definitions.hex_51.hex_b0.Def_NieYangPareto_MOP_U
import Definitions.hex_39.hex_15.Def_NieYangPareto_MOP_V
import Theorems.hex_2d.hex_51.Thm_NieYangPareto_proposition_3_1_i
import Theorems.hex_bf.hex_68.Thm_NieYangPareto_strong_duality
import Theorems.hex_d5.hex_06.Thm_NieYangPareto_exists_neg_feasible_iff_mem_V
import Theorems.hex_e3.hex_be.Thm_NieYangPareto_mem_interior_iff_omega_neg
import Theorems.hex_00.hex_e8.Thm_NieYangPareto_frontier_iff_frontier_closure

open NieYangPareto MeasureTheory

namespace NieYangParetoGoal

private lemma monomialVector_mem_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ K) :
    monomialVector d x ∈ momentCone K d := by
  refine ⟨Measure.dirac x, ?_, fun α => ?_⟩
  · have hsub : (Measure.dirac x).support ⊆ {x} :=
      Measure.support_subset_of_isClosed isClosed_singleton (by
        rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
        simp)
    exact hsub.trans (Set.singleton_subset_iff.mpr hx)
  · have hmeas : Measurable (fun z : Fin n → ℝ => monomialValue z α.1) := by
      unfold monomialValue
      exact Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac' _ _ hmeas.stronglyMeasurable]
    rfl

end NieYangParetoGoal

open NieYangParetoGoal in
theorem solution {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I)
    (hK : (interior P.K).Nonempty) :
    interior (convexHull ℝ P.U) = P.V ∧
      (Convex ℝ P.U →
        ∀ v ∈ P.obj '' P.K, P.IsWeaklyParetoValue v ↔ v ∈ frontier (closure P.V)) := by
  constructor
  · by_cases hm : m = 0
    · subst hm
      obtain ⟨x₀, hx₀_int⟩ := hK
      have hx₀ : x₀ ∈ P.K := interior_subset hx₀_int
      have hU : P.U = Set.univ := by
        ext u
        simp only [MOP.U, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨x₀, hx₀, fun i => Fin.elim0 i⟩
      have hV : P.V = Set.univ := by
        ext u
        simp only [MOP.V, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        refine ⟨monomialVector P.d x₀, monomialVector_mem_momentCone hx₀, ?_, fun i => Fin.elim0 i⟩
        simp [monomialVector, monomialValue, TmsIndex.zero]
      rw [hU, convexHull_univ, interior_univ, hV]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      ext u
      rw [mem_interior_iff_omega_neg P hK hm_pos u, strong_duality P hK hm_pos u,
        ← exists_neg_feasible_iff_mem_V P hm_pos u]
      unfold MOP.tStar
      rw [sInf_lt_iff]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, hlt⟩
        exact ⟨q, hq, EReal.coe_lt_coe_iff.mp hlt⟩
      · rintro ⟨q, hq, hlt⟩
        exact ⟨(q.1 : EReal), ⟨q, hq, rfl⟩, EReal.coe_lt_coe_iff.mpr hlt⟩
  · intro hU v hv
    rw [(proposition_3_1_i P v hv).1, frontier_iff_frontier_closure P hK hU v hv]
