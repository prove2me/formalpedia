-- Prove2me | solution 1 for FibonacciPrimAnalysis.output_with_cost_correct
-- status  : ACCEPTED   (prove)
-- author  : @lunjia
-- created : 2026-10-11T01:20:53.711048+00:00
-- url     : https://prove2.me/submissions/0d218022-093b-44aa-9bdd-4c9e64b26145

import Definitions.hex_59.hex_48.Def_Algo_prim_prim_fibonacci_Analysis
import Theorems.hex_48.hex_b8.Thm_FibonacciPrimAnalysis_summary


section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true



set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! Fibonacci-heap Prim constructs three private client sequences and one queue.
    The wrapper links the generic Prim call contract to the existing Fibonacci
    heap contract, preserving the original caller's storage and clock values. -/

namespace FibonacciPrimAnalysis

open Algo2LeanCore Algo2LeanGenerated Algo2Lean.Dijkstra
open Algo.prim.graph.Algo2LeanGenerated
open Algo.prim.prim_fibonacci
open PrimGraph PrimAnalysis





























/-- Every completed wrapper execution has the verified tree and counter bound. -/
theorem every_execution (heap after : Heap) (graph : Ref_Graph) (size root : Int)
    (heads : CollectionRef) (adjacency : Adjacency) (result : SeqRef)
    (representation : GraphRep heap graph size heads adjacency)
    (rootLower : 0 ≤ root) (rootUpper : root < size)
    (symmetric : PrimGraph.Symmetric size adjacency)
    (connected : Algo2Lean.Kruskal.ConnectedOn size.toNat (inputEdges size adjacency))
    (execution : prim_fibonacci.Run heap (graph,root) after result) :
    result = heap.nextRef ∧
      MinimumSpanningParents size adjacency root (after.read result) ∧
      OperationCounts heap after size.toNat (edgeBudget adjacency (vertexRange size)) ∧
      clockWork (Heap.cost heap after) ≤ runtimeBound size adjacency := by
  obtain ⟨verified,run,_,correct,counts,bound,_⟩ := summary heap graph size root heads adjacency
    representation rootLower rootUpper symmetric connected
  obtain ⟨rfl,rfl⟩ := execution.eq_of_call run
  exact ⟨rfl,correct,counts,bound⟩



/-- All ordinary outputs satisfy the mathematical tree specification and the
    explicit source-clock bound. -/
theorem output_with_cost_correct (heap : Heap) (graph : Ref_Graph) (size root : Int)
    (heads : CollectionRef) (adjacency : Adjacency) (output : Seq) (costs : Clocks)
    (representation : GraphRep heap graph size heads adjacency)
    (rootLower : 0 ≤ root) (rootUpper : root < size)
    (symmetric : PrimGraph.Symmetric size adjacency)
    (connected : Algo2Lean.Kruskal.ConnectedOn size.toNat (inputEdges size adjacency))
    (execution : prim_fibonacci.ReturnsWithCost (heap,graph,root) output costs) :
    MinimumSpanningParents size adjacency root output ∧
      clockWork costs ≤ runtimeBound size adjacency := by
  obtain ⟨after,result,run,value,clocks⟩ := execution
  obtain ⟨_,correct,_,bound⟩ := every_execution heap after graph size root heads adjacency result
    representation rootLower rootUpper symmetric connected run
  change after.read result = output at value
  change Heap.cost heap after = costs at clocks
  rw [←value,←clocks]
  exact ⟨correct,bound⟩

-- Main result: Correctness and running time


end FibonacciPrimAnalysis

end

set_option autoImplicit false
theorem solution :
    ∀ (heap : Algo2LeanGenerated.Heap) (graph : Algo.prim.graph.Algo2LeanGenerated.Ref_Graph)
      (size root : Int) (heads : Algo2LeanGenerated.CollectionRef)
      (adjacency : Algo2Lean.Dijkstra.Adjacency) (output : Algo2LeanGenerated.Seq)
      (costs : Algo2LeanGenerated.Clocks),
      PrimGraph.GraphRep heap graph size heads adjacency →
        LE.le.{0} (0 : Int) root →
          LT.lt.{0} root size →
            PrimGraph.Symmetric size adjacency →
              Algo2Lean.Kruskal.ConnectedOn size.toNat (PrimGraph.inputEdges size adjacency) →
                Algo.prim.prim_fibonacci.prim_fibonacci.ReturnsWithCost
                    (Prod.mk.{0, 0} heap (Prod.mk.{0, 0} graph root)) output costs →
                  PrimAnalysis.MinimumSpanningParents size adjacency root output ∧
                    LE.le.{0} (FibonacciPrimAnalysis.clockWork costs)
                      (FibonacciPrimAnalysis.runtimeBound size adjacency) :=
  FibonacciPrimAnalysis.output_with_cost_correct
