-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.coe_evalFin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:35.387873+00:00
-- url     : https://prove2.me/submissions/d2164bd1-374e-4827-ac05-7b2e8e35fc00

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Theorems.hex_3a.hex_9f.Thm_Scott1980_Neighborhood_Exercise722_coe_startFin
import Theorems.hex_6e.hex_d9.Thm_Scott1980_Neighborhood_Exercise722_coe_foldl_stepFin

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (e : SExpr) (w : List Bool) :
    (↑(evalFin e w) : Set (autState e)) = (toNFA e).eval w := by
  show (↑(w.foldl (stepFin e) (startFin e)) : Set (autState e))
    = (toNFA e).evalFrom (toNFA e).start w
  rw [coe_foldl_stepFin e w (startFin e), coe_startFin e]
end Scott1980.Neighborhood.Exercise722
