-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:49:38.153851+00:00
-- url     : https://prove2.me/submissions/0a7fec83-9231-45cf-ab7b-a498ef6cbace

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis

open WeightedThreeSetPacking.Main
open scoped BigOperators

namespace L31Aux

variable {V : Type} [Fintype V] [DecidableEq V]

theorem sum_union_le_of_nonneg {ι : Type} [DecidableEq ι] (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x)
    (s t : Finset ι) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (fun x (_ : x ∈ s ∩ t) => hf x)]

theorem sum_biUnion_le_of_nonneg {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (f : ι → ℝ)
    (hf : ∀ x, 0 ≤ f x) (C : Finset κ) (t : κ → Finset ι) :
    ∑ x ∈ C.biUnion t, f x ≤ ∑ o ∈ C, ∑ x ∈ t o, f x := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_of_nonneg f hf (t a) (s.biUnion t)]

theorem neighbors_erase (D : Analysis V) (X A : Finset V) (v : V) :
    neighbors D X (A \ {v}) = (neighbors D X A).erase v := by
  ext y
  simp only [neighbors, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_erase]
  tauto

theorem mass_neighbors_split (D : Analysis V) (o v : V) (h : v ∈ neighbors D {o} D.A) :
    mass D (neighbors D {o} D.A) = D.w v + mass D (neighbors D {o} (D.A \ {v})) := by
  rw [neighbors_erase, mass, mass, Finset.add_sum_erase _ _ h]

theorem squareMass_clawNeighborhood_le (D : Analysis V) (v : V) :
    squareMass D (clawNeighborhood D v) ≤
      D.w v ^ 2 + ∑ o ∈ claw D v, squareMass D (neighbors D {o} (D.A \ {v})) := by
  unfold squareMass clawNeighborhood
  have h1 := sum_union_le_of_nonneg (fun x => D.w x ^ 2) (fun x => sq_nonneg _) {v}
    ((claw D v).biUnion fun o => neighbors D {o} (D.A \ {v}))
  have h2 := sum_biUnion_le_of_nonneg (fun x => D.w x ^ 2) (fun x => sq_nonneg _) (claw D v)
    (fun o => neighbors D {o} (D.A \ {v}))
  simp only [Finset.sum_singleton] at h1
  linarith

/-- Per-claw slack inequality (Berman's charging, slack form). Only uses that the center
weight is positive and that `v` lies in the inclusive neighborhood of each of its talons. -/
theorem claw_charging (D : Analysis V) (v : V) (hv : 0 < D.w v)
    (hcen : ∀ o ∈ claw D v, v ∈ neighbors D {o} D.A) :
    2 * mass D (claw D v) ≤ D.w v + ∑ o ∈ claw D v, mass D (neighbors D {o} D.A) -
      (exchangeSlack D v / D.w v + separationSlack D v / D.w v) := by
  set W := D.w v with hW
  set C := claw D v with hC
  set m : V → ℝ := fun o => mass D (neighbors D {o} (D.A \ {v})) with hm
  set s : V → ℝ := fun o => squareMass D (neighbors D {o} (D.A \ {v})) with hs
  have hsplit : ∑ o ∈ C, mass D (neighbors D {o} D.A) = ∑ o ∈ C, (W + m o) :=
    Finset.sum_congr rfl fun o ho => mass_neighbors_split D o v (hcen o ho)
  have hN := squareMass_clawNeighborhood_le D v
  have hΔ : exchangeSlack D v = squareMass D (clawNeighborhood D v) - ∑ o ∈ C, D.w o ^ 2 := rfl
  have hΨ : separationSlack D v = ∑ o ∈ C, ((D.w o - W) ^ 2 + W * m o - s o) := rfl
  have hmass : mass D C = ∑ o ∈ C, D.w o := rfl
  have key : W * (W + ∑ o ∈ C, (W + m o) - 2 * ∑ o ∈ C, D.w o) -
      (exchangeSlack D v + separationSlack D v) =
      W ^ 2 - squareMass D (clawNeighborhood D v) + ∑ o ∈ C, s o := by
    rw [hΔ, hΨ]
    have e : W * (∑ o ∈ C, (W + m o)) - W * (2 * ∑ o ∈ C, D.w o) =
        ∑ o ∈ C, ((D.w o - W) ^ 2 + W * m o - s o) - ∑ o ∈ C, D.w o ^ 2 + ∑ o ∈ C, s o := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro o _
      ring
    linear_combination e
  have hle : exchangeSlack D v + separationSlack D v ≤
      W * (W + ∑ o ∈ C, (W + m o) - 2 * ∑ o ∈ C, D.w o) := by
    have : 0 ≤ W ^ 2 - squareMass D (clawNeighborhood D v) + ∑ o ∈ C, s o := by linarith
    linarith
  rw [hsplit, hmass, ← add_div]
  have : (exchangeSlack D v + separationSlack D v) / W ≤
      W + ∑ o ∈ C, (W + m o) - 2 * ∑ o ∈ C, D.w o := by
    rw [div_le_iff₀ hv]; linarith
  linarith

end L31Aux

theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : WeightedThreeSetPacking.Main.Analysis V)
    (hvalid : ValidAnalysis D)
    (hlocal : SquareLocal D 1) :
    2 * mass D D.O ≤ mass D D.A +
      (∑ o ∈ D.O, mass D (neighbors D {o} D.A)) - slackSum D D.A := by
  obtain ⟨hpos, -, -, -, -, hcen⟩ := hvalid
  have hmapsto : ∀ o ∈ D.O, D.center o ∈ D.A := by
    intro o ho
    have h := (hcen o ho).1
    simp only [neighbors, Finset.mem_filter] at h
    exact h.1
  have h1 : mass D D.O = ∑ v ∈ D.A, mass D (claw D v) := by
    rw [mass, ← Finset.sum_fiberwise_of_maps_to hmapsto]
    rfl
  have h2 : ∑ o ∈ D.O, mass D (neighbors D {o} D.A) =
      ∑ v ∈ D.A, ∑ o ∈ claw D v, mass D (neighbors D {o} D.A) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmapsto]
    rfl
  have h3 : ∀ v ∈ D.A, 2 * mass D (claw D v) ≤ D.w v +
      ∑ o ∈ claw D v, mass D (neighbors D {o} D.A) -
      (exchangeSlack D v / D.w v + separationSlack D v / D.w v) := by
    intro v hv
    apply L31Aux.claw_charging D v (hpos v (Finset.mem_union_left _ hv))
    intro o ho
    have ho' := Finset.mem_filter.mp ho
    rw [← ho'.2]
    exact (hcen o ho'.1).1
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  rw [h1, h2]
  have hA : mass D D.A = ∑ v ∈ D.A, D.w v := rfl
  have hS : slackSum D D.A = ∑ v ∈ D.A, (exchangeSlack D v / D.w v + separationSlack D v / D.w v) := rfl
  rw [hA, hS]
  linarith
