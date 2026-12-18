-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.swapO_pack
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:04:00.229303+00:00
-- url     : https://prove2.me/submissions/1e82e02a-ba28-4a9b-a01b-e9b342461b60

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} {O A S : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1) (hS : S ⊆ pairedRoots O A) :
    IsTrianglePacking G (swapO O A S) := by
  have h1 : IsTrianglePacking G (O \ S) := hO.subset Finset.sdiff_subset
  have h2 : IsTrianglePacking G (S.image (outerPageOf O A)) :=
    hA.subset (fun T hT => by
      obtain ⟨R, hRS, rfl⟩ := Finset.mem_image.mp hT
      exact outerPageOf_mem (hS hRS))
  refine h1.union h2 ?_
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨R₁, hR₁, heR₁⟩ := mem_packEdges_iff.mp he1
  obtain ⟨T₂, hT₂, heT₂⟩ := mem_packEdges_iff.mp he2
  rw [Finset.mem_sdiff] at hR₁
  obtain ⟨R₂, hR₂S, rfl⟩ := Finset.mem_image.mp hT₂
  have hne : R₁ ≠ R₂ := fun h => hR₁.2 (h ▸ hR₂S)
  exact Finset.disjoint_left.mp
    (outerPageOf_disjoint_other_root hO hAb (hS hR₂S) hR₁.1 hne) heT₂ heR₁
