-- Prove2me | solution 1 for Erdos617.cover_two_strong
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:42:47.830594+00:00
-- url     : https://prove2.me/submissions/7d481743-be6e-4f0c-9f3e-d464f5c014b7

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools
import Theorems.hex_a1.hex_82.Thm_Erdos617_cover_three

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma dg_singleton (v w : V) : dg G v {w} = if G.Adj v w then 1 else 0 := by
  unfold dg; rw [Finset.sum_singleton]

lemma Clq.mono {S T : Finset V} (h : Clq G T) (hST : S ⊆ T) : Clq G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma hasK6_of_clq {W B : Finset V} (hB : B ⊆ W) (hc : 6 ≤ B.card) (hq : Clq G B) :
    HasK6 G W := by
  obtain ⟨B', hB', hc'⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B', hB'.trans hB, hc', hq.mono hB'⟩

lemma clq_insert {v : V} {S : Finset V} (hS : Clq G S) (hv : ∀ x ∈ S, x ≠ v → G.Adj v x) :
    Clq G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy (Ne.symm hxy)
  · exact (hv x hx hxy).symm
  · exact hS x hx y hy hxy

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {W U : Finset V} {a b c : V} (hUW : U ⊆ W) (ha : a ∈ W) (hb : b ∈ W)
    (hc : c ∈ W) (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∉ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G W 3)
    (hK : ¬ HasK6 G W) :
    U.card ≤ dg G a U + dg G c U + 4 := by
  obtain ⟨T, hT⟩ : ∃ T, T = U.filter (fun u => ¬ G.Adj a u ∧ ¬ G.Adj c u) := ⟨_, rfl⟩
  have hTb : ∀ u ∈ T, G.Adj b u := by
    intro u hu
    rw [hT, Finset.mem_filter] at hu
    by_contra hbu
    have hu3 := cover_three (U := {u}) (W := W) (Finset.singleton_subset_iff.mpr (hUW hu.1))
      ha hb hc (by simp; exact fun h => haU (h ▸ hu.1)) (by simp; exact fun h => hbU (h ▸ hu.1))
      (by simp; exact fun h => hcU (h ▸ hu.1)) hab hac hbc nab nac nbc hα
    rw [dg_singleton, dg_singleton, dg_singleton] at hu3
    simp [hu.2.1, hu.2.2, hbu] at hu3
  have hTq : Clq G T := by
    intro y hy z hz hyz
    by_contra hadj
    rw [hT, Finset.mem_filter] at hy hz
    have hI : Indep G {a, c, y, z} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nac
        | exact fun h => nac h.symm
        | exact hy.2.1 | exact hy.2.2 | exact hz.2.1 | exact hz.2.2
        | exact fun h => hy.2.1 h.symm | exact fun h => hy.2.2 h.symm
        | exact fun h => hz.2.1 h.symm | exact fun h => hz.2.2 h.symm
        | exact hadj | exact fun h => hadj h.symm
    have hsub : ({a, c, y, z} : Finset V) ⊆ W := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ha
      · exact hc
      · exact hUW hy.1
      · exact hUW hz.1
    have := hα _ hsub hI
    have hay : a ≠ y := fun h => haU (h ▸ hy.1)
    have haz : a ≠ z := fun h => haU (h ▸ hz.1)
    have hcy : c ≠ y := fun h => hcU (h ▸ hy.1)
    have hcz : c ≠ z := fun h => hcU (h ▸ hz.1)
    rw [Finset.card_insert_of_notMem (by simp [hac, hay, haz]),
      Finset.card_insert_of_notMem (by simp [hcy, hcz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
    omega
  have hbT : b ∉ T := fun h => hbU (Finset.mem_filter.mp (hT ▸ h)).1
  have hT4 : T.card ≤ 4 := by
    by_contra h
    have hq : Clq G (insert b T) := clq_insert hTq (fun x hx _ => hTb x hx)
    have hsub : insert b T ⊆ W := Finset.insert_subset hb ((hT ▸ Finset.filter_subset _ _).trans hUW)
    exact hK (hasK6_of_clq hsub (by rw [Finset.card_insert_of_notMem hbT]; omega) hq)
  have hcov : U ⊆ U.filter (G.Adj a) ∪ U.filter (G.Adj c) ∪ T := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : G.Adj a u
    · left; left; exact ⟨hu, h1⟩
    · by_cases h2 : G.Adj c u
      · left; right; exact ⟨hu, h2⟩
      · right; rw [hT, Finset.mem_filter]; exact ⟨hu, h1, h2⟩
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (U.filter (G.Adj a) ∪ U.filter (G.Adj c)) T
  have := Finset.card_union_le (U.filter (G.Adj a)) (U.filter (G.Adj c))
  rw [dg_eq_card, dg_eq_card]
  omega
