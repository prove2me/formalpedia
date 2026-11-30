-- Prove2me | solution 1 for PvsNP.repeated_projection_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:19:44.99704+00:00
-- url     : https://prove2.me/submissions/03893e89-8bf7-425c-9943-ec2578924586

import Mathlib

set_option autoImplicit false

theorem solution {Word Layer : Type*}
    (words : Finset Word) (layers : Finset Layer) (good : Word → Layer → Prop)
    [DecidableRel good] (error capacity : ℕ)
    (wordHits : ∀ w ∈ words, layers.card - error ≤ (layers.filter (good w)).card)
    (layerCap : ∀ l ∈ layers, (words.filter (fun w => good w l)).card ≤ capacity) :
    words.card * (layers.card - error) ≤ layers.card * capacity := by
  calc
    words.card * (layers.card - error) = ∑ _w ∈ words, (layers.card - error) := by simp
    _ ≤ ∑ w ∈ words, (layers.filter (good w)).card := Finset.sum_le_sum wordHits
    _ = ∑ l ∈ layers, (words.filter (fun w => good w l)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _l ∈ layers, capacity := Finset.sum_le_sum layerCap
    _ = layers.card * capacity := by simp

#print axioms solution
