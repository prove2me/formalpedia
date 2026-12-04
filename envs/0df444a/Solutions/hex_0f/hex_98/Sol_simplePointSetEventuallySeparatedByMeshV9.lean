-- Prove2me | solution 1 for simplePointSetEventuallySeparatedByMeshV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:17:36.153071+00:00
-- url     : https://prove2.me/submissions/20ee7f0a-d86c-46fd-a766-c3a98e9553b5

import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.MetricSpace.Basic
open Filter Set
set_option autoImplicit false

theorem solution
    {E : Type} {T : Type} [MetricSpace T]
    (A : Finset E) (label : E → T)
    (hLabel : Set.InjOn label (A : Set E))
    {Cell : Type} (cell : Nat → T → Cell) (ε : Nat → ℝ)
    (hε : Tendsto ε atTop (nhds 0))
    (hDiameter : ∀ n x y, cell n x = cell n y → dist x y ≤ ε n) :
    ∀ᶠ n in atTop, Set.InjOn (fun a => cell n (label a)) (A : Set E) := by
  classical
  have pair (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ A) :
      ∀ᶠ n in atTop, cell n (label a) = cell n (label b) → a = b := by
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall (fun _ _ => hab)
    · have hne : label a ≠ label b := fun h => hab (hLabel ha hb h)
      have hpos : 0 < dist (label a) (label b) := dist_pos.mpr hne
      have hn : ∀ᶠ n in atTop, ε n < dist (label a) (label b) :=
        hε.eventually (Iio_mem_nhds hpos)
      filter_upwards [hn] with n hsmall he
      exact False.elim (hsmall.not_ge (hDiameter n _ _ he))
  have hA (a : E) (ha : a ∈ A) :
      ∀ᶠ n in atTop, ∀ b ∈ A, cell n (label a) = cell n (label b) → a = b := by
    exact (Filter.eventually_all_finset A).mpr (pair a ha)
  have hAA : ∀ᶠ n in atTop, ∀ a ∈ A, ∀ b ∈ A,
      cell n (label a) = cell n (label b) → a = b :=
    (Filter.eventually_all_finset A).mpr hA
  filter_upwards [hAA] with n hn a ha b hb he
  exact hn a ha b hb he
