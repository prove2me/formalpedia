-- Prove2me | solution 1 for D1Bound5.smallPairTable_0_2_graph_property_full_ring
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:31:44.328997+00:00
-- url     : https://prove2.me/submissions/b44dc635-5f8f-4944-a13f-0ed554c199af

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
import Definitions.hex_b6.hex_22.Def_D1Bound5_SmallPairGraphData13_Definitions_001
import Definitions.hex_66.hex_89.Def_D1Bound5_SmallPairGraphInputs14_Definitions_001
import Definitions.hex_70.hex_ae.Def_D1Bound5_SmallPairGraphInputs15_Definitions_001
import Definitions.hex_18.hex_97.Def_D1Bound5_SmallPairGraphInputs16_Definitions_001
import Definitions.hex_db.hex_33.Def_D1Bound5_SmallPairGraphInputs17_Definitions_001
import Definitions.hex_1f.hex_8d.Def_D1Bound5_SmallPairGraphSymmetry_Definitions
import Definitions.hex_36.hex_bc.Def_D1Bound5_SmallTripleData_Definitions
import Theorems.hex_fb.hex_e7.Thm_D1Bound5_smallPairGraphProperty_of_orbit
import Theorems.hex_d1.hex_0a.Thm_D1Bound5_smallPairRepresentative_13_graph_property
import Theorems.hex_ee.hex_c5.Thm_D1Bound5_smallPairRepresentative_14_graph_property
import Theorems.hex_3d.hex_41.Thm_D1Bound5_smallPairRepresentative_15_graph_property
import Theorems.hex_59.hex_23.Thm_D1Bound5_smallPairRepresentative_16_graph_property
import Theorems.hex_a3.hex_1c.Thm_D1Bound5_smallPairRepresentative_17_graph_property
import Theorems.hex_55.hex_1d.Thm_D1Bound5_smallPairTable_0_2_orbits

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
    (e : QuadInt 0 2 ≃+* 𝓞 K)
    (row : Finset (ℤ × ℤ)) (hrow : row ∈ smallPairTable 0 2) :
    SmallPairGraphProperty (smallCoordinateSet 0 2 row) := by
  apply smallPairProperty_of_table_orbits smallPairs_0_2
    smallPairRepresentatives_0_2 smallPairTable_0_2_orbits ?_ row
    (by simpa [smallPairTable] using hrow)
  intro rep hrep
  simp only [smallPairRepresentatives_0_2, Finset.mem_insert, Finset.mem_singleton] at hrep
  rcases hrep with rfl | rfl | rfl | rfl | rfl
  · have heq : smallCoordinateSet 0 2 {(-2,-1),(0,-1)} =
        {smallPairA_13,smallPairB_13} := by decide
    rw [heq]
    exact smallPairRepresentative_13_graph_property hK phi e
  · have heq : smallCoordinateSet 0 2 {(-2,0),(1,-1)} =
        {smallPairA_14,smallPairB_14} := by decide
    rw [heq]
    exact smallPairRepresentative_14_graph_property hK phi e
  · have heq : smallCoordinateSet 0 2 {(-1,-1),(-1,1)} =
        {smallPairA_15,smallPairB_15} := by decide
    rw [heq]
    exact smallPairRepresentative_15_graph_property hK phi e
  · have heq : smallCoordinateSet 0 2 {(-1,-1),(1,-1)} =
        {smallPairA_16,smallPairB_16} := by decide
    rw [heq]
    exact smallPairRepresentative_16_graph_property hK phi e
  · have heq : smallCoordinateSet 0 2 {(0,-2),(0,2)} =
        {smallPairA_17,smallPairB_17} := by decide
    rw [heq]
    exact smallPairRepresentative_17_graph_property hK phi e





















end D1Bound5
end
