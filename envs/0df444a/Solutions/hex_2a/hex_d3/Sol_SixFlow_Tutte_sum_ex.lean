-- Prove2me | solution 1 for SixFlow.Tutte.sum_ex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:54:51.482033+00:00
-- url     : https://prove2.me/submissions/85df294f-279a-439d-8ac2-39152c239ed4

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
public import Theorems.hex_b1.hex_e1.Thm_SixFlow_Tutte_sum_symm_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixFlow.Tutte
theorem _root_.solution (ψ : G.Dart → ℤ) (ha : ∀ d, ψ d.symm = -ψ d) : ∑ v, ex ψ v = 0 := by
  unfold ex
  rw [sum_fiberwise univ (fun d : G.Dart => d.fst) ψ]
  exact sum_symm_eq_zero ψ ha
end SixFlow.Tutte
