-- Prove2me | solution 1 for CapacityTwoLayers.six_clause_ternary_disjunction
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T14:47:49.0424+00:00
-- url     : https://prove2.me/submissions/79853ef6-012d-49d3-95dc-dc013285e8e7

import Mathlib.Data.Bool.Basic

theorem solution :
    let R := fun x y z : Bool => ∃ a b c : Bool,
      ((x || a) && (!x || !a) && (y || b) && (!y || !b) &&
       (z || c) && (!z || !c) && !(a && b && c)) = true
    let maj := fun i j k : Bool => (i && j) || (i && k) || (j && k)
    (∀ x y z, R x y z ↔ (x || y || z) = true) ∧
    R true false false ∧ R false true false ∧ R false false true ∧
    ¬ R (maj true false false) (maj false true false) (maj false false true) := by
  decide
