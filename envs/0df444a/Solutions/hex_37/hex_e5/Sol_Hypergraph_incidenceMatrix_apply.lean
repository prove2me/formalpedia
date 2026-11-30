-- Prove2me | solution 1 for Hypergraph.incidenceMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:48:46.025496+00:00
-- url     : https://prove2.me/submissions/5f310184-a087-40c2-9863-d19c024e44c3

module
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Definitions.hex_ae.hex_4c.Def_Komlos_BeckFiala

set_option autoImplicit true
@[expose] public section
public section
open Hypergraph
open Komlos Finset
variable {α : Type*} {H : Hypergraph α}
open Classical
namespace Hypergraph
theorem _root_.solution (hV : V(H).Finite) (e : (edgeSet_finite hV).toFinset)
    (x : hV.toFinset) :
    H.incidenceMatrix hV e x = if (x : α) ∈ (e : Set α) then 1 else 0 := rfl
end Hypergraph
