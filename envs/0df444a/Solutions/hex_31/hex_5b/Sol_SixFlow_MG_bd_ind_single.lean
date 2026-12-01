-- Prove2me | solution 1 for SixFlow.MG.bd_ind_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:57:14.796736+00:00
-- url     : https://prove2.me/submissions/9ce476a6-d2a2-4461-908d-282fcb5dade1

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution {e : E} (he : e ∈ M.act) (a : A) (v : V) :
    M.bd (ind {e} a) v = (if M.tgt e = v then a else 0) - (if M.src e = v then a else 0) := by
  rw [bd, Finset.sum_eq_single_of_mem e he]
  · simp [ind]
  · intro b _ hb
    simp [ind, hb]
end SixFlow.MG
