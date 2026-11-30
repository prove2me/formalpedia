-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.shifted_minors_product_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:24:27.8497+00:00
-- url     : https://prove2.me/submissions/ead11934-a49a-4b5b-a633-d57b39053103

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
import Theorems.hex_29.hex_5d.Thm_ColomboGeneralK2_OddSeparatedPowers_shiftedLeft_minor_signed_pos
import Theorems.hex_ac.hex_5e.Thm_ColomboGeneralK2_OddSeparatedPowers_shiftedRight_minor_signed_pos

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m r : Nat} {c : ℝ} {y z : Fin m → ℝ}
    (hy : StrictMono y) (hz : StrictMono z) (hypos : ∀ i, 0 < c - y i)
    (hzpos : ∀ j, 0 < z j - c) (e : Fin m ↪o Fin (r + 1)) :
    0 < ((shiftedLeft m r c y).submatrix id e).det *
      ((shiftedRight m r c z).submatrix e id).det := by
  have hL := shiftedLeft_minor_signed_pos hy hypos e
  have hR := shiftedRight_minor_signed_pos hz hzpos e
  have hprod := mul_pos hL hR
  rcases Int.units_eq_one_or (Fin.revPerm (n := m)).sign with hs | hs
  · simpa [hs] using hprod
  · simp [hs] at hprod
    nlinarith
end ColomboGeneralK2.OddSeparatedPowers
