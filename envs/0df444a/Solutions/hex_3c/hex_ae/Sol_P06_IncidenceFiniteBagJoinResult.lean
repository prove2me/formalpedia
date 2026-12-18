-- Prove2me | solution 1 for P06_IncidenceFiniteBagJoinResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T12:03:57.516942+00:00
-- url     : https://prove2.me/submissions/703a9d5a-0b67-4231-8788-c7183ba57eee

import Definitions.hex_47.hex_04.Def_P06_IncidenceFiniteBagEdgeJoin

/-! This is only the finite-bag, no-forget edge/join identity. It is not a
complete nice-decomposition dynamic program or an IPS completeness theorem. -/

namespace P06IncidenceFiniteBagEdgeJoin

open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem finite_bag_join_split_incidence_edges_no_overlap
    {Clause Variable : Type*} [Fintype Clause] [Fintype Variable]
    [DecidableEq Clause] [DecidableEq Variable]
    (bagClauses : Finset Clause) (bagVariables : Finset Variable)
    (x z : (↥bagVariables) → R)
    (hz : ∀ v, z v = -(x v * x v + x v))
    (A B : FiniteBagTable (R := R) bagClauses bagVariables)
    (whole left right :
      List ((↥bagClauses) × (↥bagVariables) × Bool))
    (hsplit : left ++ right = whole) (hnodup : whole.Nodup)
    (selectors : (↥bagClauses) → Bool) :
    (IncidenceIPS.tensorRepresent x
      (IncidenceIPS.tensorTableJoin z
        (processIncidenceEdges z A left)
        (processIncidenceEdges z B right) selectors) =
      (IncidenceIPS.tensorRepresent x (A selectors) *
        incidenceEdgeWeight x selectors whole) *
      IncidenceIPS.tensorRepresent x (B selectors)) ∧
    (∀ edge, edge ∈ left → edge ∈ right → False) := by
  constructor
  · exact finite_bag_join_split_incidence_edges bagClauses bagVariables x z hz A B
      whole left right hsplit selectors
  · have hparts : left.Nodup ∧ right.Nodup ∧
        ∀ a, a ∈ left → ∀ b, b ∈ right → a ≠ b := by
      exact (List.nodup_append).mp (by simpa [hsplit] using hnodup)
    intro edge hleft hright
    exact hparts.2.2 edge hleft edge hright rfl

end P06IncidenceFiniteBagEdgeJoin

/-- Contract root declaration; metadata binds this exact statement. -/
theorem solution {R : Type*} [CommRing R]
    {Clause Variable : Type*} [Fintype Clause] [Fintype Variable]
    [DecidableEq Clause] [DecidableEq Variable]
    (bagClauses : Finset Clause) (bagVariables : Finset Variable)
    (x z : (↥bagVariables) → R)
    (hz : ∀ v, z v = -(x v * x v + x v))
    (A B : P06IncidenceFiniteBagEdgeJoin.FiniteBagTable
      (R := R) bagClauses bagVariables)
    (whole left right :
      List ((↥bagClauses) × (↥bagVariables) × Bool))
    (hsplit : left ++ right = whole) (hnodup : whole.Nodup)
    (selectors : (↥bagClauses) → Bool) :
    (IncidenceIPS.tensorRepresent x
      (IncidenceIPS.tensorTableJoin z
        (P06IncidenceFiniteBagEdgeJoin.processIncidenceEdges z A left)
        (P06IncidenceFiniteBagEdgeJoin.processIncidenceEdges z B right)
        selectors) =
      (IncidenceIPS.tensorRepresent x (A selectors) *
        P06IncidenceFiniteBagEdgeJoin.incidenceEdgeWeight x selectors whole) *
      IncidenceIPS.tensorRepresent x (B selectors)) ∧
    (∀ edge, edge ∈ left → edge ∈ right → False) := by
  exact P06IncidenceFiniteBagEdgeJoin.finite_bag_join_split_incidence_edges_no_overlap
    bagClauses bagVariables x z hz A B whole left right hsplit hnodup selectors

#check _root_.solution
#print axioms _root_.solution
