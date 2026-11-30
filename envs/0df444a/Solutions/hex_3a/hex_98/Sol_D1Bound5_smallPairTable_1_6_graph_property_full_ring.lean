-- Prove2me | solution 1 for D1Bound5.smallPairTable_1_6_graph_property_full_ring
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:31:41.9349+00:00
-- url     : https://prove2.me/submissions/c7b0a249-caa1-4907-af85-f12e5dc5ddcb

import Init
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_98.hex_91.Def_D1Bound5_SmallExtensionSymmetry_Definitions
import Definitions.hex_01.hex_08.Def_D1Bound5_SmallPairClassificationData_Definitions
import Definitions.hex_fb.hex_8c.Def_D1Bound5_SmallPairGraphInputs46_Definitions_001
import Definitions.hex_0f.hex_3d.Def_D1Bound5_SmallPairGraphInputs47_Definitions_001
import Definitions.hex_1f.hex_8d.Def_D1Bound5_SmallPairGraphSymmetry_Definitions
import Definitions.hex_36.hex_bc.Def_D1Bound5_SmallTripleData_Definitions
import Theorems.hex_fb.hex_e7.Thm_D1Bound5_smallPairGraphProperty_of_orbit
import Theorems.hex_af.hex_04.Thm_D1Bound5_smallPairRepresentative_46_graph_property
import Theorems.hex_73.hex_f3.Thm_D1Bound5_smallPairRepresentative_47_graph_property
import Theorems.hex_d4.hex_f8.Thm_D1Bound5_smallPairTable_1_6_orbits

section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt

private theorem smallPairProperty_of_table_orbits {tau nu : ℤ}
    (table : List (Finset (ℤ × ℤ))) (reps : Finset (Finset (ℤ × ℤ)))
    (horbits : table.toFinset = reps.biUnion (smallTripleOrbit tau))
    (hreps : ∀ row ∈ reps, SmallPairGraphProperty (smallCoordinateSet tau nu row))
    (row : Finset (ℤ × ℤ)) (hrow : row ∈ table) :
    SmallPairGraphProperty (smallCoordinateSet tau nu row) := by
  have h : row ∈ reps.biUnion (smallTripleOrbit tau) := by
    rw [← horbits]
    exact List.mem_toFinset.mpr hrow
  obtain ⟨rep, hrep, horbit⟩ := Finset.mem_biUnion.mp h
  exact smallPairGraphProperty_of_orbit rep row (hreps rep hrep) horbit



















theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    (e : QuadInt 1 6 ≃+* 𝓞 K)
    (row : Finset (ℤ × ℤ)) (hrow : row ∈ smallPairTable 1 6) :
    SmallPairGraphProperty (smallCoordinateSet 1 6 row) := by
  apply smallPairProperty_of_table_orbits smallPairs_1_6
    smallPairRepresentatives_1_6 smallPairTable_1_6_orbits ?_ row
    (by simpa [smallPairTable] using hrow)
  intro rep hrep
  simp only [smallPairRepresentatives_1_6, Finset.mem_insert, Finset.mem_singleton] at hrep
  rcases hrep with rfl | rfl
  · have heq : smallCoordinateSet 1 6 {(-1,-1),(-2,1)} =
        {smallPairA_46,smallPairB_46} := by decide
    rw [heq]
    exact smallPairRepresentative_46_graph_property hK phi e
  · have heq : smallCoordinateSet 1 6 {(-1,-1),(1,-1)} =
        {smallPairA_47,smallPairB_47} := by decide
    rw [heq]
    exact smallPairRepresentative_47_graph_property hK phi e





end D1Bound5
end
