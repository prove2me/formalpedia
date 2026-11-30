-- Prove2me | solution 1 for Scott1980.Neighborhood.PeanoModel.graph_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:45:03.631323+00:00
-- url     : https://prove2.me/submissions/3a409f17-1ace-458f-9b6a-2e0821b02747

import Mathlib.Tactic
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v
open Scott1980.Neighborhood.PeanoModel
variable {M : Type u} {N : Type v}
namespace Scott1980.Neighborhood.PeanoModel
theorem _root_.solution (P : PeanoModel M) (Q : PeanoModel N) {k : N}
    (h : Graph P Q P.zero k) : k = Q.zero := by
  generalize hz : P.zero = z at h
  cases h with
  | base => rfl
  | step _ => exact absurd hz (P.zero_ne_succ _)
end Scott1980.Neighborhood.PeanoModel
