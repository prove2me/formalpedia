-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.shifted_coordinates_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:21:53.983995+00:00
-- url     : https://prove2.me/submissions/ea510f31-3b7a-4e39-bb13-4d1ea8f83e82

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m : Nat} {c : ℝ} {y z : Fin m → ℝ}
    (hy : ∀ i, y i < c) (hz : ∀ j, c < z j) :
    (∀ i, 0 < c - y i) ∧ (∀ j, 0 < z j - c) := by
  constructor
  · intro i
    linarith [hy i]
  · intro j
    linarith [hz j]
end ColomboGeneralK2.OddSeparatedPowers
