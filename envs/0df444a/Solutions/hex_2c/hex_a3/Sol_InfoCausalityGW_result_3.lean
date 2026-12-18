-- Prove2me | solution 1 for InfoCausalityGW.result_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:02:47.614018+00:00
-- url     : https://prove2.me/submissions/0c57b20b-6c70-4547-9e46-fb59075ca432

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples
import Theorems.hex_f2.hex_82.Thm_InfoCausalityGW_theorem_4
import Theorems.hex_ca.hex_61.Thm_InfoCausalityGW_corollary_2

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace InfoCausalityGW.R3

/-- The non-signalling set is convex. -/
lemma ns_convex : Convex ℝ {P : Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2) | IsNonSignaling P} := by
  intro P hP Q hQ s t hs ht hst
  obtain ⟨hP0, hP1, hP2, hP3⟩ := hP
  obtain ⟨hQ0, hQ1, hQ2, hQ3⟩ := hQ
  refine ⟨fun a b x y => ?_, fun x y => ?_, fun b x x' y => ?_, fun a x y y' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hP0 a b x y
    have := hQ0 a b x y
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hP1, hQ1]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hP2 b x x' y, hQ2 b x x' y]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hP3 a x y y', hQ3 a x y y']

lemma det_ns (α : Fin 3 → Fin 2) (β : Fin 3 → Fin 2) : IsNonSignaling (detBehavior α β) := by
  refine ⟨fun a b x y => ?_, fun x y => ?_, fun b x x' y => ?_, fun a x y y' => ?_⟩
  · simp only [detBehavior]; split_ifs <;> norm_num
  · simp only [detBehavior]
    rw [← Finset.sum_mul_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    generalize α x = u
    generalize β y = v
    fin_cases u <;> fin_cases v <;> simp
  · simp only [detBehavior]
    rw [← Finset.sum_mul, ← Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_two]
    generalize α x = u
    generalize α x' = u'
    fin_cases u <;> fin_cases u' <;> simp
  · simp only [detBehavior]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    generalize β y = v
    generalize β y' = v'
    fin_cases v <;> fin_cases v' <;> simp

lemma pstar_ns : IsNonSignaling Pstar := by
  refine ⟨fun a b x y => ?_, fun x y => ?_, fun b x x' y => ?_, fun a x y y' => ?_⟩
  · fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      simp [Pstar, Plam, row4] <;> norm_num
  · fin_cases x <;> fin_cases y <;> simp [Pstar, Plam, row4, Fin.sum_univ_two] <;> norm_num
  · fin_cases b <;> fin_cases x <;> fin_cases x' <;> fin_cases y <;>
      simp [Pstar, Plam, row4, Fin.sum_univ_two] <;> norm_num
  · fin_cases a <;> fin_cases x <;> fin_cases y <;> fin_cases y' <;>
      simp [Pstar, Plam, row4, Fin.sum_univ_two] <;> norm_num

end InfoCausalityGW.R3

open InfoCausalityGW.R3

/-- **Result 3** (Insufficiency of general IC; arXiv:2610.06604v1, p. 4). There is a convex set `S`
of `(3, 3, 2, 2)` non-signalling behaviours containing the local set, with `S ⊆ IC_∞` (every
finite family of independent boxes from `S` satisfies information causality for every database
length and every protocol), and a behaviour `P* ∈ S` with `P* ∉ Q_c` (7). -/
theorem solution :
    ∃ S : Set (Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2)),
      (∀ P ∈ S, IsNonSignaling P) ∧ Convex ℝ S ∧ LocalSet ⊆ S ∧ ICSet S ∧
      ∃ P ∈ S, P ∉ QuantumCommuting := by
  refine ⟨S32, ?_, convex_convexHull ℝ _, ?_, ?_, Pstar, ?_, InfoCausalityGW.corollary_2.2⟩
  · intro P hP
    have hsub : LocalSet ∪ {Pstar} ⊆
        {P : Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2) | IsNonSignaling P} := by
      intro Q hQ
      rcases hQ with hQ | hQ
      · have hdet : Set.range (fun αβ : (Fin 3 → Fin 2) × (Fin 3 → Fin 2) =>
            detBehavior αβ.1 αβ.2) ⊆
            {P : Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2) | IsNonSignaling P} := by
          rintro _ ⟨αβ, rfl⟩
          exact det_ns αβ.1 αβ.2
        exact convexHull_min hdet ns_convex hQ
      · rw [Set.mem_singleton_iff] at hQ
        rw [hQ]
        exact pstar_ns
    exact convexHull_min hsub ns_convex hP
  · exact (Set.subset_union_left).trans (subset_convexHull ℝ _)
  · intro n c boxes hboxes
    exact (InfoCausalityGW.theorem_4 c boxes hboxes n).1
  · exact subset_convexHull ℝ _ (Set.mem_union_right _ rfl)
