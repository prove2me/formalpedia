-- Prove2me | Definitions.hex_e5.hex_b7.Def_OneMfld_FinitelyCharted
-- name    : OneMfld_FinitelyCharted
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:36:53.291628+00:00
-- url     : https://prove2.me/theorems/e5b771e7-925a-4f65-9c28-6b0f8d4090eb
-- title:
--   Finitely Charted
-- statement:
--   Definitions and structural lemmas for Finitely Charted, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/FinitelyCharted.lean

import Mathlib
set_option autoImplicit true
variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
variable
  {M : Type*}
  [TopologicalSpace M]
noncomputable def choose_charts [CompactSpace M] [ht : ChartedSpace H M] : { ht' : ChartedSpace H M | Set.Finite ht'.atlas ∧ ht'.atlas ⊆ ht.atlas } := by
  let U : M → Set M := by
    intro x
    exact (ht.chartAt x).source
  let hUo : (i : M) → IsOpen (U i) := by
    intro x
    exact (ChartedSpace.chartAt x).open_source
  let hsU : (Set.univ : Set M) ⊆ ⋃ (i : M), U i := by
    intro x hx
    simp only [Set.mem_iUnion]
    use x
    exact ChartedSpace.mem_chart_source x

  have hc := IsCompact.elim_finite_subcover CompactSpace.isCompact_univ U hUo hsU

  let t := Classical.choose hc
  have t' := Classical.choose_spec hc

  let f (x : M) : { x' : M | x' ∈ t ∧ x ∈ (ht.chartAt x').source } := by
    have : x ∈ ⋃ i ∈ t, U i := by exact t' trivial
    simp only [Set.mem_iUnion, exists_prop] at this
    have hx := Classical.choose_spec this
    use Classical.choose this
    simp only [Set.mem_ofPred_eq]
    apply And.intro
    · exact hx.1
    · dsimp [U] at hx
      exact hx.2

  use { chartAt := by
            intro x
            exact ht.chartAt (f x).1
        , atlas := Set.image ht.chartAt t
        , chart_mem_atlas := by
            intro x
            apply Set.mem_image_of_mem ChartedSpace.chartAt
            refine Finset.mem_coe.mpr ?_
            exact (f x).2.1
        , mem_chart_source := by
            intro x
            exact (f x).2.2
  }

  simp only [Set.mem_ofPred_eq, Set.image_subset_iff]
  apply And.intro
  · exact Set.toFinite (ht.chartAt '' ↑t)
  · intro x hx
    simp only [Set.mem_preimage, chart_mem_atlas]


