-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise722.singleDFA_evalFrom_none
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:53.430371+00:00
-- url     : https://prove2.me/submissions/d4e238c1-a3fb-42fc-bc4f-b2e957c26c08

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (σ : List Bool) (w : List Bool) :
    (singleDFA σ).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [DFA.evalFrom_cons]; exact ih
end Scott1980.Neighborhood.Exercise722
