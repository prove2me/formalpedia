-- Prove2me | solution 1 for HsVirial.graphNBCandidate_toggleEdge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:19.740285+00:00
-- url     : https://prove2.me/submissions/621a7a93-ae57-4d3f-ad74-49f4e4a82585

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local norm_cast] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.mem_cycleEdgeFinset

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
omit [Fintype V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {A : Finset (Sym2 V)} {e : Sym2 V}
    (h : IsGraphNBCandidate G A e) :
    IsGraphNBCandidate G (toggleEdge A e) e := by
  rcases h with ⟨C, hC, heC, hmax, hsub⟩
  refine ⟨C, hC, heC, hmax, ?_⟩
  intro x hx
  have hxA : x ∈ A := hsub hx
  have hxe : x ≠ e := by
    intro hxe
    subst x
    exact (Finset.ne_of_mem_erase hx) rfl
  by_cases heA : e ∈ A
  · simp [toggleEdge, heA, hxe, hxA]
  · simp [toggleEdge, heA, hxA]
end HsVirial
