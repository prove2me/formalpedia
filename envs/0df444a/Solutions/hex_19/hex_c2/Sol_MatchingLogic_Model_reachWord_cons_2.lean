-- Prove2me | solution 2 for MatchingLogic.Model.reachWord_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:53:25.100654+00:00
-- url     : https://prove2.me/submissions/78df41f3-62c5-407e-a11a-a4513b7b8edc

module
public import Definitions.hex_7c.hex_f1.Def_LeanPool_MatchingLogic_Semantics
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Lattice
public import Definitions.hex_21.hex_55.Def_LeanPool_MatchingLogic_Boxes
set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature} {Var : Type}
open MatchingLogic.Model
variable (M : Model S)
theorem solution (e : Coord S) (p : List (Coord S)) (u v : M.carrier) :
    M.reachWord (e :: p) u v ↔ ∃ w, M.stepAt e u w ∧ M.reachWord p w v := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
