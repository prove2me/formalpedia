-- Prove2me | solution 1 for ThreeFlow.fwd_symm_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:00:05.119885+00:00
-- url     : https://prove2.me/submissions/5662c498-5777-4077-8f95-496fec3f81ab

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
public import Definitions.hex_5b.hex_3b.Def_ThreeFlowLib_ThreeFlowBridge

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj]
namespace ThreeFlow
theorem _root_.solution (d : G.Dart) : fwd G d.symm ↔ ¬ fwd G d := by
  have hne : d.fst ≠ d.snd := d.adj.ne
  have : (Fintype.equivFin V d.fst : ℕ) ≠ Fintype.equivFin V d.snd := by
    intro h
    exact hne ((Fintype.equivFin V).injective (Fin.ext h))
  simp only [fwd, Dart.symm, Prod.fst_swap, Prod.snd_swap]
  omega
end ThreeFlow
