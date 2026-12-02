-- Prove2me | solution 1 for SquareMaximality.Dual.reachableComponentGraph_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:22:54.311378+00:00
-- url     : https://prove2.me/submissions/1d1e7f88-b05c-4562-b033-f6980aa5acc3

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
section
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace InjectiveGraphHom
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
end InjectiveGraphHom
private theorem reachableComponentGraph_reachable_iff
    {V : Type*} {G : SimpleGraph V} {a : V}
    (u v : ReachableVertex G a) :
    (reachableComponentGraph G a).Reachable u v ↔
      G.Reachable u.1 v.1 := by
  constructor
  · intro huv
    exact huv.map
      { toFun := Subtype.val
        map_rel' := fun h ↦ h }
  · intro huv
    rw [SimpleGraph.reachable_iff_reflTransGen] at huv ⊢
    have liftFrom (w : V)
        (huw : Relation.ReflTransGen G.Adj u.1 w) :
        ∃ w' : ReachableVertex G a, w'.1 = w ∧
          Relation.ReflTransGen (reachableComponentGraph G a).Adj u w' := by
      induction huw with
      | refl => exact ⟨u, rfl, Relation.ReflTransGen.refl⟩
      | @tail y z _ hyz ih =>
          obtain ⟨y', rfl, huy'⟩ := ih
          let z' : ReachableVertex G a :=
            ⟨z, y'.2.trans hyz.reachable⟩
          refine ⟨z', rfl, huy'.tail ?_⟩
          exact hyz
    obtain ⟨v', hv', huv'⟩ := liftFrom v.1 huv
    have hvEq : v' = v := Subtype.ext hv'
    exact hvEq ▸ huv'
end Dual
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} (G : SimpleGraph V) (a : V) :
    (reachableComponentGraph G a).Connected := by
  let a' : ReachableVertex G a := ⟨a, SimpleGraph.Reachable.refl a⟩
  letI : Nonempty (ReachableVertex G a) := ⟨a'⟩
  apply SimpleGraph.Connected.mk
  intro u v
  apply (reachableComponentGraph_reachable_iff u v).mpr
  exact u.2.symm.trans v.2
end SquareMaximality.Dual
