-- Prove2me | solution 2 for Scott1980.Neighborhood.PeanoModel.Graph.swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:40:51.193037+00:00
-- url     : https://prove2.me/submissions/0be7471d-fe06-41ea-b70b-7c2d21a2529b

import Mathlib.Tactic
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v
open Scott1980.Neighborhood.PeanoModel
variable {M : Type u} {N : Type v}
namespace Scott1980.Neighborhood.PeanoModel
namespace Graph
theorem _root_.solution {P : PeanoModel M} {Q : PeanoModel N} {m : M} {n : N}
    (h : Graph P Q m n) : Graph Q P n m := by
  induction h with
  | base => exact Graph.base
  | step _ ih => exact Graph.step ih
end Graph
end Scott1980.Neighborhood.PeanoModel
