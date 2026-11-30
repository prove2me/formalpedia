-- Prove2me | solution 1 for FiniteLP.Rat.sum_dite_subtype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:29:09.429369+00:00
-- url     : https://prove2.me/submissions/61bca54d-1c68-4648-8980-4452baab6861

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Lift
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Algebra.Order.Field.Rat
public import Definitions.hex_90.hex_36.Def_ErdosPaperI_RationalFarkas

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open FiniteLP FiniteLP.Rat
universe u v
variable {J : Type u} {N : Type v}
namespace FiniteLP.Rat
theorem _root_.solution {J : Type u} [Fintype J] (p : J → Prop) [DecidablePred p]
    (f : {j : J // p j} → ℚ) :
    ∑ j : J, (if h : p j then f ⟨j, h⟩ else 0) = ∑ j : {j : J // p j}, f j := by
  classical
  have h1 :
      ∑ j : J, (if h : p j then f ⟨j, h⟩ else 0)
        = ∑ j ∈ Finset.univ.filter p, (if h : p j then f ⟨j, h⟩ else 0) := by
    refine (Finset.sum_filter_of_ne ?_).symm
    intro j _ hj
    by_contra hcon
    exact hj (dif_neg hcon)
  rw [h1, Finset.sum_subtype (p := p) (s := Finset.univ.filter p)
    (fun x => by simp) (f := fun j => if h : p j then f ⟨j, h⟩ else 0)]
  exact Finset.sum_congr rfl fun j _ => by simp [j.2]
end FiniteLP.Rat
